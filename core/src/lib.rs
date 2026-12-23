#![no_std]
#![forbid(unsafe_code)]
/// Keep the C layout checks next to the fields they constrain.
macro_rules! wire {
    ($(#[$attr:meta])* $name:ident $size:literal {$($f:ident:$ty:ty=$off:literal),+}) => {
        $(#[$attr])* #[repr(C)] pub struct $name { $(pub $f:$ty),+ }
        #[cfg(not(charon))] const _: () = {
            assert!(core::mem::size_of::<$name>() == $size);
            $(assert!(core::mem::offset_of!($name,$f) == $off);)+
        };
    };
}
pub mod activity;
pub mod clock;
pub mod correlation;
pub mod event;
pub mod ring;
pub mod rm_proto;
pub mod timeline;

#[cfg(not(charon))]
mod atomic;
pub mod fecs;
pub mod graph;
pub mod hw_stamp;
pub mod pc;
pub mod pma;
pub mod report;
