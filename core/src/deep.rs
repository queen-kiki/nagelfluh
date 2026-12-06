//! Deep walks: every recursion whose depth follows the depth of data, a value or a program
//! runs inside `deep`, so deep input grows the stack instead of overflowing it.

/// The stack that must be left before a walk goes one step deeper.
const RED_ZONE: usize = 128 * 1024;

/// The stack added when less than `RED_ZONE` is left.
const STACK_STEP: usize = 2 * 1024 * 1024;

/// Runs `walk`, on more stack when little is left.
pub fn deep<T>(walk: impl FnOnce() -> T) -> T {
    stacker::maybe_grow(RED_ZONE, STACK_STEP, walk)
}
