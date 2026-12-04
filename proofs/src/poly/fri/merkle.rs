//! Binary Merkle trees over Blake2b-256.

use blake2b_simd::Params;
use rayon::prelude::*;

/// A Blake2b-256 digest.
pub type Digest = [u8; 32];

const LEAF_PREFIX: u8 = 0;
const NODE_PREFIX: u8 = 1;

/// The digest of a leaf holding `data`.
pub fn hash_leaf(data: &[u8]) -> Digest {
    let mut state = Params::new().hash_length(32).to_state();
    state.update(&[LEAF_PREFIX]).update(data);
    state.finalize().as_bytes().try_into().expect("a 32-byte digest")
}

fn hash_node(left: &Digest, right: &Digest) -> Digest {
    let mut state = Params::new().hash_length(32).to_state();
    state.update(&[NODE_PREFIX]).update(left).update(right);
    state.finalize().as_bytes().try_into().expect("a 32-byte digest")
}

/// A binary Merkle tree, with every layer stored from the leaves up.
#[derive(Clone, Debug)]
pub struct MerkleTree {
    layers: Vec<Vec<Digest>>,
}

impl MerkleTree {
    /// The tree whose leaves have the digests `leaves`.
    ///
    /// # Panics
    ///
    /// Panics if the number of leaves is not a power of two.
    pub fn new(leaves: Vec<Digest>) -> Self {
        assert!(
            leaves.len().is_power_of_two(),
            "the number of leaves of a Merkle tree must be a power of two"
        );
        let mut layers = vec![leaves];
        while layers.last().unwrap().len() > 1 {
            let next = (layers.last().unwrap().par_chunks(2))
                .map(|pair| hash_node(&pair[0], &pair[1]))
                .collect();
            layers.push(next);
        }
        MerkleTree { layers }
    }

    /// The root of the tree.
    pub fn root(&self) -> Digest {
        self.layers.last().unwrap()[0]
    }

    /// The siblings of the path from leaf `index` to the root, from the leaves
    /// up.
    pub fn path(&self, mut index: usize) -> Vec<Digest> {
        let siblings = self.layers[..self.layers.len() - 1].iter().map(|layer| {
            let sibling = layer[index ^ 1];
            index >>= 1;
            sibling
        });
        siblings.collect()
    }

    /// The digests that, with the leaves at `indices`, determine the root:
    /// level by level from the leaves up, the siblings that are not computed
    /// from the leaves, in increasing order.
    ///
    /// The indices must be distinct and increasing.
    pub fn multi_path(&self, indices: &[usize]) -> Vec<Digest> {
        let mut proof = vec![];
        let mut known = indices.to_vec();
        for layer in &self.layers[..self.layers.len() - 1] {
            let mut i = 0;
            let mut parents = vec![];
            while i < known.len() {
                let index = known[i];
                if index & 1 == 0 && known.get(i + 1) == Some(&(index + 1)) {
                    i += 1;
                } else {
                    proof.push(layer[index ^ 1]);
                }
                parents.push(index >> 1);
                i += 1;
            }
            known = parents;
        }
        proof
    }
}

/// Whether the digests returned by `sibling`, in the order of
/// [`MerkleTree::multi_path`], authenticate `leaves`, pairs of an index and a
/// digest with distinct and increasing indices, in the tree of depth `depth`
/// and root `root`.
pub fn verify_multi_path(
    root: &Digest,
    depth: u32,
    mut leaves: Vec<(usize, Digest)>,
    mut sibling: impl FnMut() -> Option<Digest>,
) -> bool {
    if leaves.is_empty() || leaves.windows(2).any(|w| w[0].0 >= w[1].0) {
        return false;
    }
    for _ in 0..depth {
        let mut i = 0;
        let mut parents = Vec::with_capacity(leaves.len());
        while i < leaves.len() {
            let (index, node) = leaves[i];
            let parent = match leaves.get(i + 1) {
                Some((next, right)) if index & 1 == 0 && *next == index + 1 => {
                    i += 1;
                    hash_node(&node, right)
                }
                _ => {
                    let Some(s) = sibling() else { return false };
                    match index & 1 {
                        0 => hash_node(&node, &s),
                        _ => hash_node(&s, &node),
                    }
                }
            };
            parents.push((index >> 1, parent));
            i += 1;
        }
        leaves = parents;
    }
    leaves == [(0, *root)]
}

/// Whether `path` authenticates `leaf` as leaf `index` of the tree of root
/// `root`.
pub fn verify_path(root: &Digest, mut index: usize, leaf: Digest, path: &[Digest]) -> bool {
    let computed = path.iter().fold(leaf, |node, sibling| {
        let parent = match index & 1 {
            0 => hash_node(&node, sibling),
            _ => hash_node(sibling, &node),
        };
        index >>= 1;
        parent
    });
    index == 0 && computed == *root
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_paths() {
        let leaves: Vec<_> = (0..8u8).map(|i| hash_leaf(&[i])).collect();
        let tree = MerkleTree::new(leaves.clone());
        for (i, leaf) in leaves.iter().enumerate() {
            let path = tree.path(i);
            assert_eq!(path.len(), 3);
            assert!(verify_path(&tree.root(), i, *leaf, &path));
            assert!(!verify_path(&tree.root(), i ^ 1, *leaf, &path));
            assert!(!verify_path(&tree.root(), i + 8, *leaf, &path));
        }
    }

    #[test]
    fn test_multi_paths() {
        let leaves: Vec<_> = (0..16u8).map(|i| hash_leaf(&[i])).collect();
        let tree = MerkleTree::new(leaves.clone());
        let verify = |indices: &[usize], proof: &[Digest]| {
            let opened = indices.iter().map(|&i| (i, leaves[i])).collect();
            let mut proof = proof.iter().copied();
            verify_multi_path(&tree.root(), 4, opened, || proof.next()) && proof.next().is_none()
        };
        for indices in [
            vec![0],
            vec![0, 1],
            vec![1, 2, 7],
            vec![3, 4, 5, 15],
            (0..16).collect(),
        ] {
            let proof = tree.multi_path(&indices);
            assert!(verify(&indices, &proof));
            assert!(!verify(&indices, &proof[..proof.len().saturating_sub(1)]) || proof.is_empty());
            let mut wrong = indices.clone();
            wrong[0] ^= 1;
            wrong.sort();
            assert!(wrong.windows(2).any(|w| w[0] == w[1]) || !verify(&wrong, &proof));
        }
        assert_eq!(tree.multi_path(&(0..16).collect::<Vec<_>>()).len(), 0);
        assert_eq!(tree.multi_path(&[0, 15]).len(), 6);
    }
}
