//! Stack growth for deep recursive walks over terms and programs.

/// Stack kept free before a walk nests deeper, and the size of each new segment, bytes.
const STACK_RED_ZONE: usize = 256 * 1024;
const STACK_SEGMENT: usize = 8 * 1024 * 1024;

/// Runs `work` on a fresh stack segment when little of the current one is left: every walk
/// whose depth follows the depth of a value goes through it, so a deep term cannot overflow.
pub fn deep<T>(work: impl FnOnce() -> T) -> T {
    stacker::maybe_grow(STACK_RED_ZONE, STACK_SEGMENT, work)
}
