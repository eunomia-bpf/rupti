#![no_std]
#![forbid(unsafe_code)]
pub mod clock;
pub mod event;
#[cfg(kani)]
mod proofs;
pub mod ring;
pub mod rm_proto;
pub mod stats;

#[cfg(not(charon))]
mod atomic;
pub mod fecs;
pub mod graph;
pub mod pc;
pub mod pma;
pub mod report;
