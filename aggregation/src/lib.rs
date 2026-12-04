//! A toolkit for proof aggregation of midnight-proofs.

#![deny(rustdoc::broken_intra_doc_links)]
#![deny(missing_debug_implementations)]
#![deny(missing_docs)]

// #[doc = include_str!("../README.md")]

extern crate core;

#[cfg(feature = "hash-based-pcs")]
pub mod goldilocks_ivc;
pub mod ivc;
pub mod multi_circuit_aggregator;
