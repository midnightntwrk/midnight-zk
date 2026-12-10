//! Binary Merkle trees over a hash of field elements.

use std::fmt::Debug;

use blake2b_simd::{Params, State as Blake2bState};
#[cfg(feature = "dev-curves")]
use ff::Field;
#[cfg(feature = "dev-curves")]
use midnight_curves::goldilocks::{
    Goldilocks,
    poseidon::{WIDTH, permutation, permutations},
};
use rayon::prelude::*;

use crate::transcript::FieldEncoding;
#[cfg(feature = "dev-curves")]
use crate::transcript::{PoseidonGoldilocks, poseidon_goldilocks::RATE};

/// A 32-byte digest.
pub type Digest = [u8; 32];

/// A hash of leaves of elements of `F`, and of pairs of digests.
pub trait MerkleHash<F>: Clone + Debug + Send + Sync + 'static {
    /// The digest of a leaf holding `values`.
    fn hash_leaf(values: &[F]) -> Digest;

    /// The digest of a node of children `left` and `right`.
    fn hash_node(left: &Digest, right: &Digest) -> Digest;

    /// The digests of leaves holding `leaves[i]`, all of the same length.
    fn hash_leaves(leaves: &[Vec<F>]) -> Vec<Digest> {
        leaves.iter().map(|values| Self::hash_leaf(values)).collect()
    }

    /// The digests of the nodes of children `children[2i]` and
    /// `children[2i + 1]`.
    fn hash_nodes(children: &[Digest]) -> Vec<Digest> {
        children.chunks(2).map(|pair| Self::hash_node(&pair[0], &pair[1])).collect()
    }
}

const LEAF_PREFIX: u8 = 0;
const NODE_PREFIX: u8 = 1;

/// Blake2b-256 of the encodings, prefixed by whether they are a leaf or a node.
impl<F: FieldEncoding> MerkleHash<F> for Blake2bState {
    fn hash_leaf(values: &[F]) -> Digest {
        let mut state = Params::new().hash_length(32).to_state();
        state.update(&[LEAF_PREFIX]);
        values.iter().for_each(|v| {
            state.update(&v.encode());
        });
        state.finalize().as_bytes().try_into().expect("a 32-byte digest")
    }

    fn hash_node(left: &Digest, right: &Digest) -> Digest {
        let mut state = Params::new().hash_length(32).to_state();
        state.update(&[NODE_PREFIX]).update(left).update(right);
        state.finalize().as_bytes().try_into().expect("a 32-byte digest")
    }
}

/// The elements of a digest of [`PoseidonGoldilocks`], each from 8 bytes in
/// little-endian order.
#[cfg(feature = "dev-curves")]
pub fn digest_elements(digest: &Digest) -> [Goldilocks; 4] {
    core::array::from_fn(|i| {
        Goldilocks::from(u64::from_le_bytes(digest[8 * i..][..8].try_into().unwrap()))
    })
}

/// The digest of [`PoseidonGoldilocks`] whose elements are the first 4 of
/// `elements`.
#[cfg(feature = "dev-curves")]
pub fn elements_digest(elements: &[Goldilocks]) -> Digest {
    let bytes: Vec<u8> = elements[..4].iter().flat_map(|e| e.encode()).collect();
    bytes.try_into().unwrap()
}

/// A leaf is absorbed by chunks of 8 elements overwriting the rate, from a
/// state whose capacity starts with a 1. A node is the permutation of its
/// children followed by zeros. Both output the first 4 elements of the state.
#[cfg(feature = "dev-curves")]
impl MerkleHash<Goldilocks> for PoseidonGoldilocks {
    fn hash_leaf(values: &[Goldilocks]) -> Digest {
        let mut state = [Goldilocks::ZERO; WIDTH];
        state[RATE] = Goldilocks::ONE;
        for chunk in values.chunks(RATE) {
            state[..chunk.len()].copy_from_slice(chunk);
            state = permutation(state);
        }
        elements_digest(&state)
    }

    fn hash_node(left: &Digest, right: &Digest) -> Digest {
        let mut state = [Goldilocks::ZERO; WIDTH];
        state[..4].copy_from_slice(&digest_elements(left));
        state[4..8].copy_from_slice(&digest_elements(right));
        elements_digest(&permutation(state))
    }

    fn hash_leaves(leaves: &[Vec<Goldilocks>]) -> Vec<Digest> {
        let len = leaves.first().map_or(0, Vec::len);
        let mut states = vec![[Goldilocks::ZERO; WIDTH]; leaves.len()];
        states.iter_mut().for_each(|state| state[RATE] = Goldilocks::ONE);
        for start in (0..len).step_by(RATE) {
            for (state, values) in states.iter_mut().zip(leaves) {
                let chunk = &values[start..len.min(start + RATE)];
                state[..chunk.len()].copy_from_slice(chunk);
            }
            permutations(&mut states);
        }
        states.iter().map(|state| elements_digest(state)).collect()
    }

    fn hash_nodes(children: &[Digest]) -> Vec<Digest> {
        let mut states: Vec<_> = (children.chunks(2))
            .map(|pair| {
                let mut state = [Goldilocks::ZERO; WIDTH];
                state[..4].copy_from_slice(&digest_elements(&pair[0]));
                state[4..8].copy_from_slice(&digest_elements(&pair[1]));
                state
            })
            .collect();
        permutations(&mut states);
        states.iter().map(|state| elements_digest(state)).collect()
    }
}

/// The number of leaves, or of nodes, hashed together by a thread.
pub(crate) const BATCH: usize = 64;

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
    pub fn new<F, H: MerkleHash<F>>(leaves: Vec<Digest>) -> Self {
        assert!(
            leaves.len().is_power_of_two(),
            "the number of leaves of a Merkle tree must be a power of two"
        );
        let mut layers = vec![leaves];
        while layers.last().unwrap().len() > 1 {
            let next = (layers.last().unwrap().par_chunks(2 * BATCH))
                .map(H::hash_nodes)
                .collect::<Vec<_>>()
                .concat();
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

    /// The digests that, with the leaves at `indices`, determine the cap of
    /// `2^log_cap` nodes, and so the root: level by level from the leaves up
    /// to the cap, the siblings that are not computed from the leaves, then
    /// the nodes of the cap that are not, all in increasing order.
    ///
    /// The indices must be distinct and increasing.
    pub fn multi_path(&self, indices: &[usize], log_cap: u32) -> Vec<Digest> {
        let mut proof = vec![];
        let mut known = indices.to_vec();
        let cap = self.layers.len() - 1 - log_cap as usize;
        for layer in &self.layers[..cap] {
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
        let cap = self.layers[cap].iter().enumerate();
        proof.extend(cap.filter(|(i, _)| known.binary_search(i).is_err()).map(|(_, d)| *d));
        proof
    }
}

/// The root determined by `leaves`, the digests of distinct increasing
/// indices of a tree of depth `depth`, and the digests of
/// [`MerkleTree::multi_path`] with a cap of `2^log_cap` nodes given by
/// `sibling`, with the path of every leaf up to the cap, and the cap. `None`
/// if the indices are not increasing or a digest is missing.
pub fn expand_multi_path<F, H: MerkleHash<F>>(
    depth: u32,
    log_cap: u32,
    leaves: &[(usize, Digest)],
    mut sibling: impl FnMut() -> Option<Digest>,
) -> Option<(Digest, Vec<Vec<Digest>>, Vec<Digest>)> {
    if leaves.is_empty() || leaves.windows(2).any(|w| w[0].0 >= w[1].0) {
        return None;
    }
    let mut paths = vec![vec![]; leaves.len()];
    // Every node with the leaves below it.
    let mut nodes: Vec<_> =
        leaves.iter().enumerate().map(|(j, (i, d))| (*i, *d, vec![j])).collect();
    for _ in log_cap..depth {
        let mut parents = Vec::with_capacity(nodes.len());
        let mut children = Vec::with_capacity(2 * nodes.len());
        let mut it = nodes.into_iter().peekable();
        while let Some((index, node, below)) = it.next() {
            let (left, right, mut below) = match it.peek() {
                Some((next, ..)) if index & 1 == 0 && *next == index + 1 => {
                    let (_, right, right_below) = it.next().unwrap();
                    below.iter().for_each(|j| paths[*j].push(right));
                    right_below.iter().for_each(|j| paths[*j].push(node));
                    (node, right, [below, right_below].concat())
                }
                _ => {
                    let s = sibling()?;
                    below.iter().for_each(|j| paths[*j].push(s));
                    match index & 1 {
                        0 => (node, s, below),
                        _ => (s, node, below),
                    }
                }
            };
            below.sort_unstable();
            children.extend([left, right]);
            parents.push((index >> 1, below));
        }
        let digests = H::hash_nodes(&children);
        nodes = parents.into_iter().zip(digests).map(|((i, below), d)| (i, d, below)).collect();
    }
    let mut nodes = nodes.into_iter().peekable();
    let cap: Vec<Digest> = (0..1 << log_cap)
        .map(|i| match nodes.next_if(|(j, ..)| *j == i) {
            Some((_, d, _)) => Some(d),
            None => sibling(),
        })
        .collect::<Option<_>>()?;
    if nodes.next().is_some() {
        return None;
    }
    let mut layer = cap.clone();
    while layer.len() > 1 {
        layer = H::hash_nodes(&layer);
    }
    Some((layer[0], paths, cap))
}

/// Whether `leaves` and the digests given by `sibling` determine `root`, as
/// in [`expand_multi_path`].
pub fn verify_multi_path<F, H: MerkleHash<F>>(
    root: &Digest,
    depth: u32,
    log_cap: u32,
    leaves: Vec<(usize, Digest)>,
    sibling: impl FnMut() -> Option<Digest>,
) -> bool {
    expand_multi_path::<F, H>(depth, log_cap, &leaves, sibling).is_some_and(|(r, ..)| r == *root)
}

/// Whether `path` authenticates `leaf` as leaf `index` of the tree of root
/// `root`.
pub fn verify_path<F, H: MerkleHash<F>>(
    root: &Digest,
    mut index: usize,
    leaf: Digest,
    path: &[Digest],
) -> bool {
    let computed = path.iter().fold(leaf, |node, sibling| {
        let parent = match index & 1 {
            0 => H::hash_node(&node, sibling),
            _ => H::hash_node(sibling, &node),
        };
        index >>= 1;
        parent
    });
    index == 0 && computed == *root
}

#[cfg(test)]
mod tests {
    use midnight_curves::Fq as F;

    use super::*;

    type H = Blake2bState;

    fn leaf(i: u64) -> Digest {
        <H as MerkleHash<F>>::hash_leaf(&[F::from(i)])
    }

    #[test]
    fn test_paths() {
        let leaves: Vec<_> = (0..8).map(leaf).collect();
        let tree = MerkleTree::new::<F, H>(leaves.clone());
        for (i, leaf) in leaves.iter().enumerate() {
            let path = tree.path(i);
            assert_eq!(path.len(), 3);
            assert!(verify_path::<F, H>(&tree.root(), i, *leaf, &path));
            assert!(!verify_path::<F, H>(&tree.root(), i ^ 1, *leaf, &path));
            assert!(!verify_path::<F, H>(&tree.root(), i + 8, *leaf, &path));
        }
    }

    #[test]
    fn test_multi_paths() {
        let leaves: Vec<_> = (0..16).map(leaf).collect();
        let tree = MerkleTree::new::<F, H>(leaves.clone());
        for log_cap in [0, 2, 4] {
            let verify = |indices: &[usize], proof: &[Digest]| {
                let opened = indices.iter().map(|&i| (i, leaves[i])).collect();
                let mut proof = proof.iter().copied();
                verify_multi_path::<F, H>(&tree.root(), 4, log_cap, opened, || proof.next())
                    && proof.next().is_none()
            };
            for indices in [
                vec![0],
                vec![0, 1],
                vec![1, 2, 7],
                vec![3, 4, 5, 15],
                (0..16).collect(),
            ] {
                let proof = tree.multi_path(&indices, log_cap);
                assert!(verify(&indices, &proof));
                assert!(
                    !verify(&indices, &proof[..proof.len().saturating_sub(1)]) || proof.is_empty()
                );
                let mut wrong = indices.clone();
                wrong[0] ^= 1;
                wrong.sort();
                assert!(wrong.windows(2).any(|w| w[0] == w[1]) || !verify(&wrong, &proof));
                let opened: Vec<_> = indices.iter().map(|&i| (i, leaves[i])).collect();
                let mut siblings = proof.iter().copied();
                let (_, paths, cap) =
                    expand_multi_path::<F, H>(4, log_cap, &opened, || siblings.next()).unwrap();
                assert_eq!(cap, tree.layers[4 - log_cap as usize]);
                for (&i, path) in indices.iter().zip(paths) {
                    assert_eq!(path, tree.path(i)[..4 - log_cap as usize]);
                }
            }
        }
        assert_eq!(tree.multi_path(&(0..16).collect::<Vec<_>>(), 0).len(), 0);
        assert_eq!(tree.multi_path(&[0, 15], 0).len(), 6);
        assert_eq!(tree.multi_path(&[0, 15], 2).len(), 6);
    }
}
