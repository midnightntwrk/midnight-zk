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
}
