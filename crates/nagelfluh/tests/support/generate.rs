//! Programs with places from a seed, for the properties of checking and staging: a small
//! deterministic generator, so proptest does not shrink them. Builds kernel programs and small
//! kernel values; knows nothing of what a test checks about them.

use std::sync::Arc;

use nagelfluh::kernel::{Program, Term, field, named, num_type, number, sum, tuple, unit, univ};

/// The label generated records and lookups use.
pub const LABEL: &str = "l";

pub fn n(x: f64) -> Term {
    number(x, 0)
}

pub fn or(a: &Term, b: &Term) -> Term {
    sum(&[a.clone(), b.clone()]).unwrap()
}

pub fn pair(a: &Term, b: &Term) -> Term {
    tuple(&[a.clone(), b.clone()]).unwrap()
}

pub fn constant(t: Term) -> Program {
    Program::Constant(t)
}

pub fn lambda(domain: Term, body: Program) -> Program {
    Program::lambda(constant(domain), body)
}

pub fn apply_at(place: u32, function: Program, argument: Program) -> Program {
    Program::at(place, Program::apply(function, argument))
}

/// SplitMix64.
pub struct Seed(pub u64);

impl Seed {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }
}

/// Small values on level 0: literals, a name, `()`, a record, pairs and sums of them.
pub fn value(seed: &mut Seed, depth: u32) -> Term {
    let leaf = |seed: &mut Seed| match seed.below(5) {
        0 => n(1.0),
        1 => n(2.0),
        2 => named("x", 0),
        3 => unit(),
        _ => field(LABEL, 0, &n(1.0)).unwrap(),
    };
    if depth == 0 {
        return leaf(seed);
    }
    match seed.below(4) {
        0 => pair(&value(seed, depth - 1), &value(seed, depth - 1)),
        1 => or(&value(seed, depth - 1), &value(seed, depth - 1)),
        _ => leaf(seed),
    }
}

/// Domains on level 1.
pub fn domain(seed: &mut Seed) -> Term {
    match seed.below(6) {
        0 => num_type(1),
        1 => number(1.0, 1),
        2 => named("x", 1),
        3 => pair(&num_type(1), &num_type(1)),
        4 => field(LABEL, 1, &num_type(1)).unwrap(),
        _ => univ(0),
    }
}

pub struct Generator {
    pub seed: Seed,
    places: u32,
    /// Builtins with their arities, applied in some programs; none by default.
    builtins: Vec<(Term, usize)>,
}

impl Generator {
    pub fn new(seed: u64) -> Generator {
        Generator::with_builtins(seed, Vec::new())
    }

    /// A generator that also applies `builtins` (each with its arity) to generated arguments.
    pub fn with_builtins(seed: u64, builtins: Vec<(Term, usize)>) -> Generator {
        Generator {
            seed: Seed(seed),
            places: 0,
            builtins,
        }
    }

    fn place(&mut self) -> u32 {
        self.places += 1;
        self.places
    }

    /// A program with `bound` variables in scope.
    pub fn program(&mut self, bound: usize, depth: u32) -> Program {
        if depth == 0 {
            return self.leaf(bound);
        }
        let sub = |g: &mut Generator| g.program(bound, depth - 1);
        if !self.builtins.is_empty() && self.seed.below(3) == 0 {
            let (builtin, arity) = self.builtins[self.seed.below(self.builtins.len())].clone();
            let place = self.place();
            let applied = (0..arity).fold(constant(builtin), |f, _| Program::apply(f, sub(self)));
            return Program::at(place, applied);
        }
        match self.seed.below(8) {
            0 => Program::Tuple(vec![sub(self), sub(self)]),
            1 => Program::Sum(vec![sub(self), sub(self)]),
            2 => {
                let place = self.place();
                let position = self.seed.below(2);
                Program::at(place, Program::Project(Arc::new(sub(self)), position))
            }
            3 => {
                let place = self.place();
                Program::at(place, Program::Get(Arc::new(sub(self)), LABEL.into()))
            }
            4 | 5 => {
                let place = self.place();
                let d = domain(&mut self.seed);
                let body = self.program(bound + 1, depth - 1);
                apply_at(place, lambda(d, body), sub(self))
            }
            _ => self.leaf(bound),
        }
    }

    fn leaf(&mut self, bound: usize) -> Program {
        match self.seed.below(3) {
            0 => constant(value(&mut self.seed, 0)),
            _ => Program::Variable(self.seed.below(bound)),
        }
    }
}
