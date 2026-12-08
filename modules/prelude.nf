// What every file has in scope, unless it says `#![no_std]`.
#![no_std]

// The type of the types of the values on level 0.
def Type :: Univ@2 = Univ@1;

// Any data: every run of atoms, on any levels.
def Any :: Atom* = Atom*;
