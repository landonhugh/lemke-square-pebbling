//! pebbling-rs 1.1.0: exact pebbling solvability, unsolvable-configuration search,
//! and weight-function-lemma (WFL) certificate checking, aimed at Graham's conjecture
//! for the Lemke square L□L. Zero dependencies.
pub mod graph;
pub mod solve;
pub mod wfl;
pub mod bnb;
pub mod search;
pub const VERSION: &str = concat!("pebbling-rs ", env!("CARGO_PKG_VERSION"));
