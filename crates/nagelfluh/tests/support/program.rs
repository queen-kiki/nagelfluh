//! The reference for programs (`Nagelfluh.lean` section 13): an interpreter over the model's
//! finite sets. A function value is its domain set, its body and its environment; application
//! follows `Term.beta`: the argument restricted to the domain, `!` when nothing is left, else the
//! body with the parameter bound to that whole set; a sum of functions is applied word by word.
//! Functions are never compared as sets of steps: one function is within another when they are
//! equal, or by [11.5] when the wider one ignores its parameter, the same decidable rule the
//! kernel uses, here computed on sets. Calls nothing in the kernel.

use super::{Lang, Letter, boxed, get, lift, one, proj, sum, tup, up, within_patterns, zero};

/// A program with constants of type `C`; variables are de Bruijn indices.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Prog<C> {
    Var(usize),
    Const(C),
    Tup(Box<Prog<C>>, Box<Prog<C>>),
    Sum(Box<Prog<C>>, Box<Prog<C>>),
    Box(Box<Prog<C>>),
    Lift(Box<Prog<C>>),
    Proj(usize, Box<Prog<C>>),
    Get(String, Box<Prog<C>>),
    App(Box<Prog<C>>, Box<Prog<C>>),
    /// Domain, body.
    Lam(Box<Prog<C>>, Box<Prog<C>>),
}

impl<C: Clone> Prog<C> {
    /// The same program with every constant through `f`.
    pub fn map<D>(&self, f: &impl Fn(&C) -> D) -> Prog<D> {
        let m = |p: &Prog<C>| Box::new(p.map(f));
        match self {
            Prog::Var(k) => Prog::Var(*k),
            Prog::Const(c) => Prog::Const(f(c)),
            Prog::Tup(a, b) => Prog::Tup(m(a), m(b)),
            Prog::Sum(a, b) => Prog::Sum(m(a), m(b)),
            Prog::Box(a) => Prog::Box(m(a)),
            Prog::Lift(a) => Prog::Lift(m(a)),
            Prog::Proj(i, a) => Prog::Proj(*i, m(a)),
            Prog::Get(l, a) => Prog::Get(l.clone(), m(a)),
            Prog::App(a, b) => Prog::App(m(a), m(b)),
            Prog::Lam(a, b) => Prog::Lam(m(a), m(b)),
        }
    }

    /// Whether variable `index` occurs.
    pub fn mentions(&self, index: usize) -> bool {
        match self {
            Prog::Var(k) => *k == index,
            Prog::Const(_) => false,
            Prog::Box(a) | Prog::Lift(a) | Prog::Proj(_, a) | Prog::Get(_, a) => a.mentions(index),
            Prog::Tup(a, b) | Prog::Sum(a, b) | Prog::App(a, b) => {
                a.mentions(index) || b.mentions(index)
            }
            Prog::Lam(d, b) => d.mentions(index) || b.mentions(index + 1),
        }
    }
}

/// A program of the reference.
pub type Program = Prog<Lang<Letter>>;

/// `Term.up`: every constant lifted, every lambda domain lifted, nothing else.
pub fn up_program(p: &Program) -> Program {
    p.map(&|c| lift(c, up))
}

/// A function value.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Function {
    pub domain: Lang<Letter>,
    pub body: Program,
    pub env: Vec<Lang<Letter>>,
    /// For a lifted function: the domain before the lift, all it takes as argument.
    pub arguments: Option<Lang<Letter>>,
}

impl Function {
    pub fn lifted(&self) -> Function {
        Function {
            domain: lift(&self.domain, up),
            body: up_program(&self.body),
            env: self.env.iter().map(|v| lift(v, up)).collect(),
            arguments: Some(self.domain.clone()),
        }
    }

    pub fn result_on(&self, argument: &Lang<Letter>) -> Lang<Letter> {
        let mut env = self.env.clone();
        env.push(argument.clone());
        eval(&self.body, &env)
    }

    /// [11.5] for a wider function that ignores its parameter, when all `narrower` takes is known.
    pub fn holds(&self, narrower: &Function) -> bool {
        let argument = match (&narrower.arguments, narrower.body.mentions(0)) {
            (_, false) => zero(),
            (Some(arguments), true) => arguments.clone(),
            (None, true) => return false,
        };
        !self.body.mentions(0)
            && within_patterns(&narrower.domain, &self.domain)
            && within_patterns(&narrower.result_on(&argument), &self.result_on(&zero()))
    }
}

/// The value of `p` with `env` for its free variables, innermost last.
pub fn eval(p: &Program, env: &[Lang<Letter>]) -> Lang<Letter> {
    let e = |p: &Program| eval(p, env);
    match p {
        Prog::Var(k) => env[env.len() - 1 - k].clone(),
        Prog::Const(c) => c.clone(),
        Prog::Tup(a, b) => tup(&e(a), &e(b)),
        Prog::Sum(a, b) => sum(&e(a), &e(b)),
        Prog::Box(a) => boxed(&e(a)),
        Prog::Lift(a) => lift(&e(a), up),
        Prog::Proj(i, a) => proj(*i, &e(a)),
        Prog::Get(l, a) => get(l, &e(a)),
        Prog::App(f, x) => apply(&e(f), &e(x)),
        Prog::Lam(d, body) => Lang::from([vec![Letter::Fun(Box::new(Function {
            domain: e(d),
            body: (**body).clone(),
            env: env.to_vec(),
            arguments: None,
        }))]]),
    }
}

/// `F X`, word by word of `F`.
pub fn apply(f: &Lang<Letter>, x: &Lang<Letter>) -> Lang<Letter> {
    let mut result = zero();
    for word in f {
        let part = match word.as_slice() {
            [] if within_patterns(&one(), x) => one(),
            [Letter::Fun(function)] => {
                let fitting = restrict(x, &function.domain);
                if fitting.is_empty() {
                    zero()
                } else {
                    function.result_on(&fitting)
                }
            }
            _ => zero(),
        };
        result = sum(&result, &part);
    }
    result
}

/// `X/D`: the words of `x` whose lift is in `domain`, an intersection over finite sets. A
/// function the kernel's rule neither shows within a function of the domain nor shows to share
/// no argument with every one is kept, as the kernel keeps it.
pub fn restrict(x: &Lang<Letter>, domain: &Lang<Letter>) -> Lang<Letter> {
    x.iter()
        .filter(|u| {
            within_patterns(&lift(&Lang::from([(*u).clone()]), up), domain)
                || undecided_function(u, domain)
        })
        .cloned()
        .collect()
}

fn undecided_function(word: &[Letter], domain: &Lang<Letter>) -> bool {
    let [Letter::Fun(function)] = word else {
        return false;
    };
    domain.iter().any(|piece| match piece.as_slice() {
        [Letter::Fun(wider)] => !restrict(&function.domain, &wider.domain).is_empty(),
        _ => false,
    })
}
