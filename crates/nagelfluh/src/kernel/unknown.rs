//! Values not known yet: the input of a program that does not exist when the program is
//! evaluated (the position of a pixel, the time). An `Unknown` atom stands for exactly one value
//! of a type atom, the same one wherever it appears; what a program gives on unknowns is its
//! result in terms of them. `unknowns` builds the value of an input of a type, `substitute` fills
//! the values in once they are known; a computed unknown whose parts become known is computed.
//! Knows boxes, closures, builtins and computed unknowns as formers, the hook
//! `Symbol::as_input` for every other kind of atom.
//!
//! `substitute` goes into boxes and into the domain and environment of a closure; it does not go
//! into the body of a closure, a program whose constants are written by the user and never hold
//! an unknown.

use std::{
    collections::{BTreeSet, HashMap},
    fmt::{self, Formatter},
};

use super::{
    alternatives::{AlgebraError, Former, alternatives, from_alternatives, push_new},
    boxed::{Boxed, boxed},
    builtin::{Builtin, PrimitiveError},
    closure::Closure,
    computed::Computed,
    filter::Filtered,
    fitting::{AtomPart, part},
    looped::LoopOutput,
    of_type::of_type,
    sum::nothing,
    term::{Symbol, Term},
    tuple::tuple,
};

/// What a not-yet-known value of an atom, read as a type, is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsInput {
    /// The type has exactly one value, its `lower`: a name or a literal one level up.
    OneValue,
    /// A base type: one fresh unknown of it.
    Base,
    /// A box: the box of the unknowns of its content.
    Boxed,
    /// Not supported as the type of an input.
    Unsupported,
}

/// Hands out identities of unknowns; two calls of `fresh` on one counter never give the same.
#[derive(Debug, Clone, Default)]
pub struct Identities {
    next: u64,
}

impl Identities {
    pub fn new() -> Identities {
        Identities::default()
    }

    pub fn fresh(&mut self) -> u64 {
        let identity = self.next;
        self.next += 1;
        identity
    }
}

/// The symbol of one value not known yet, of the type atom `type_atom`, one level up. Two are
/// the same atom exactly when their identities are equal.
#[derive(Clone, Debug)]
pub struct Unknown {
    pub identity: u64,
    pub type_atom: Term,
}

impl PartialEq for Unknown {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}

impl Symbol for Unknown {
    type Children = ();

    /// `?identity`.
    fn display(&self, _: &(), f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "?{}", self.identity)
    }

    /// Its type atom: `u :: T` by the ordinary rule.
    fn lift(&self, _: &()) -> Option<Term> {
        Some(self.type_atom.clone())
    }

    /// One level below its type atom.
    fn on_level(&self, _: &(), level: u32) -> bool {
        self.type_atom.on_level(level + 1)
    }

    /// One level below its type atom's.
    fn levels(&self, _: &(), into: &mut BTreeSet<u32>) {
        let mut above = BTreeSet::new();
        self.type_atom.levels(&mut above);
        into.extend(above.into_iter().filter_map(|level| level.checked_sub(1)));
    }

    fn part_within(&self, _: &(), domain: &Term) -> AtomPart {
        part_of_one_value(&Term::new(self.clone(), ()), &self.type_atom, domain)
    }
}

/// The part within `domain` of `value`, one value of `type_atom` not known yet: all of it when
/// the domain atom is or holds the type; nothing when they share nothing; else whether the value
/// is in the domain is not known yet.
pub(super) fn part_of_one_value(value: &Term, type_atom: &Term, domain: &Term) -> AtomPart {
    if domain == type_atom || domain.holds(type_atom) {
        return AtomPart::Parts(vec![value.clone()]);
    }
    let Some(values) = type_atom.lower_atom() else {
        return AtomPart::Unknown;
    };
    match part(&values, domain) {
        Ok(shared) if shared.exact && shared.term == nothing() => AtomPart::Disjoint,
        _ => AtomPart::Unknown,
    }
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum UnknownError {
    #[error(transparent)]
    Algebra(#[from] AlgebraError),
    #[error(transparent)]
    Primitive(#[from] PrimitiveError),
    #[error("input type {type_of_input} has no alternative")]
    NoAlternative { type_of_input: Term },
    #[error("input type {type_of_input} has {count} alternatives, not one")]
    SeveralAlternatives { type_of_input: Term, count: usize },
    #[error("{atom} is not supported as an input type")]
    Unsupported { atom: Term },
    #[error("value {value} for ?{identity} is not one atom")]
    NotOneAtom { identity: u64, value: Term },
    #[error("value {value} for ?{identity} is not of type {type_atom}")]
    WrongType {
        identity: u64,
        value: Term,
        type_atom: Term,
    },
}

/// The value of an input of type `type_of_input` not known yet, built atom by atom from the
/// type's single alternative (`AsInput`), fresh identities taken from `identities`.
pub fn unknowns(type_of_input: &Term, identities: &mut Identities) -> Result<Term, UnknownError> {
    let mut words = alternatives(type_of_input);
    match words.len() {
        0 => Err(UnknownError::NoAlternative {
            type_of_input: type_of_input.clone(),
        }),
        1 => Ok(tuple(&word_unknowns(&words.remove(0), identities)?)?),
        count => Err(UnknownError::SeveralAlternatives {
            type_of_input: type_of_input.clone(),
            count,
        }),
    }
}

fn word_unknowns(word: &[Term], identities: &mut Identities) -> Result<Vec<Term>, UnknownError> {
    word.iter()
        .map(|atom| atom_unknown(atom, identities))
        .collect()
}

/// The value of one type atom; a type on level 0 has no values below it.
fn atom_unknown(atom: &Term, identities: &mut Identities) -> Result<Term, UnknownError> {
    let unsupported = || UnknownError::Unsupported { atom: atom.clone() };
    let below = atom.lower_atom().ok_or_else(unsupported)?;
    match atom.as_input() {
        AsInput::OneValue => Ok(below),
        AsInput::Base => Ok(Term::new(
            Unknown {
                identity: identities.fresh(),
                type_atom: atom.clone(),
            },
            (),
        )),
        AsInput::Boxed => {
            let (Boxed, inside) = atom.get::<Boxed>().ok_or_else(unsupported)?;
            Ok(Term::new(Boxed, word_unknowns(inside, identities)?))
        }
        AsInput::Unsupported => Err(unsupported()),
    }
}

/// `term` with every unknown that has a value in `values` (by identity) replaced by it, in
/// normal form again. A value must be one atom of the unknown's type atom.
pub fn substitute(term: &Term, values: &[(u64, Term)]) -> Result<Term, UnknownError> {
    for (identity, value) in values {
        check_value(*identity, value, term)?;
    }
    substitute_checked(term, values)
}

/// A value for `identity` is one atom, of the type atom of the unknown with that identity in
/// `term` where it occurs there.
fn check_value(identity: u64, value: &Term, term: &Term) -> Result<(), UnknownError> {
    let not_one = || UnknownError::NotOneAtom {
        identity,
        value: value.clone(),
    };
    match alternatives(value).as_slice() {
        [word] if word.len() == 1 => {}
        _ => return Err(not_one()),
    }
    let Some(type_atom) = type_of_identity(term, identity) else {
        return Ok(());
    };
    if of_type(value, &type_atom)? {
        return Ok(());
    }
    Err(UnknownError::WrongType {
        identity,
        value: value.clone(),
        type_atom,
    })
}

/// The identities of the unknowns `term` depends on, at any depth: what a value computed from
/// inputs not known yet reads. Each shared node is visited once.
pub fn unknowns_in(term: &Term) -> std::collections::BTreeSet<u64> {
    let mut found = std::collections::BTreeSet::new();
    let mut seen = std::collections::HashSet::new();
    collect_unknowns(term, &mut found, &mut seen);
    found
}

fn collect_unknowns(
    term: &Term,
    found: &mut std::collections::BTreeSet<u64>,
    seen: &mut std::collections::HashSet<usize>,
) {
    if !seen.insert(term.address()) {
        return;
    }
    if let Some((unknown, ())) = term.get::<Unknown>() {
        found.insert(unknown.identity);
        return;
    }
    if let Some((closure, ())) = term.get::<Closure>() {
        for inside in std::iter::once(&closure.domain)
            .chain(&closure.environment)
            .chain(&closure.arguments)
        {
            collect_unknowns(inside, found, seen);
        }
        return;
    }
    term.clone().map_children(&mut |child| {
        collect_unknowns(&child, found, seen);
        child
    });
}

/// The type atom of the unknown `identity` where it occurs in `term`.
fn type_of_identity(term: &Term, identity: u64) -> Option<Term> {
    alternatives(term)
        .iter()
        .flatten()
        .find_map(|atom| atom_type_of_identity(atom, identity))
}

fn atom_type_of_identity(atom: &Term, identity: u64) -> Option<Term> {
    if let Some((unknown, ())) = atom.get::<Unknown>() {
        return (unknown.identity == identity).then(|| unknown.type_atom.clone());
    }
    if let Some((closure, ())) = atom.get::<Closure>() {
        return std::iter::once(&closure.domain)
            .chain(&closure.environment)
            .chain(&closure.arguments)
            .find_map(|t| type_of_identity(t, identity));
    }
    let mut found = None;
    atom.clone().map_children(&mut |child| {
        if found.is_none() {
            found = type_of_identity(&child, identity);
        }
        child
    });
    found
}

/// The values to fill in, and what each computed unknown met so far became, by address: a
/// term shares its computed unknowns, so each is computed again once.
struct Filling<'a> {
    values: &'a [(u64, Term)],
    done: HashMap<usize, (Term, Term)>,
}

fn substitute_checked(term: &Term, values: &[(u64, Term)]) -> Result<Term, UnknownError> {
    let mut filling = Filling {
        values,
        done: HashMap::new(),
    };
    filling.term(term)
}

impl Filling<'_> {
    fn term(&mut self, term: &Term) -> Result<Term, UnknownError> {
        let mut words = Vec::new();
        for (part, word) in alternatives(term).iter().enumerate() {
            let atoms = word
                .iter()
                .map(|atom| self.atom(atom))
                .collect::<Result<Vec<_>, _>>()?;
            for found in alternatives(&tuple(&atoms)?) {
                push_new(&mut words, found, Former::Sum { part })?;
            }
        }
        Ok(from_alternatives(words))
    }

    fn all(&mut self, terms: &[Term]) -> Result<Vec<Term>, UnknownError> {
        terms.iter().map(|t| self.term(t)).collect()
    }

    fn atom(&mut self, atom: &Term) -> Result<Term, UnknownError> {
        if let Some((unknown, ())) = atom.get::<Unknown>() {
            let value = self.values.iter().find(|(id, _)| *id == unknown.identity);
            return Ok(value.map_or_else(|| atom.clone(), |(_, v)| v.clone()));
        }
        if let Some((Boxed, inside)) = atom.get::<Boxed>() {
            let content = self.term(&tuple(inside)?)?;
            return Ok(boxed(&content)?);
        }
        if let Some((closure, ())) = atom.get::<Closure>() {
            return self.closure(closure);
        }
        if let Some((builtin, held)) = atom.get::<Builtin>() {
            return Ok(Term::new(builtin.clone(), self.all(held)?));
        }
        if let Some((output, children)) = atom.get::<LoopOutput>() {
            if let Some((_, done)) = self.done.get(&atom.address()) {
                return Ok(done.clone());
            }
            let [count, initial, body, state] = children;
            let filled_children = [
                self.term(count)?,
                self.term(initial)?,
                self.term(body)?,
                self.term(state)?,
            ];
            let filled = output.rebuild(filled_children)?;
            self.done
                .insert(atom.address(), (atom.clone(), filled.clone()));
            return Ok(filled);
        }
        if let Some((filtered, children)) = atom.get::<Filtered>() {
            let [parameters, signal, fresh, time] = children;
            let filled = [
                self.term(parameters)?,
                self.term(signal)?,
                fresh.clone(),
                self.term(time)?,
            ];
            return Ok(Term::new(filtered.clone(), filled));
        }
        if let Some((computed, arguments)) = atom.get::<Computed>() {
            if let Some((_, done)) = self.done.get(&atom.address()) {
                return Ok(done.clone());
            }
            let filled = computed.rebuild(&self.all(arguments)?)?;
            self.done
                .insert(atom.address(), (atom.clone(), filled.clone()));
            return Ok(filled);
        }
        Ok(atom.clone())
    }

    fn closure(&mut self, closure: &Closure) -> Result<Term, UnknownError> {
        let filled = Closure {
            domain: self.term(&closure.domain)?,
            body: closure.body.clone(),
            environment: self.all(&closure.environment)?,
            arguments: closure
                .arguments
                .as_ref()
                .map(|t| self.term(t))
                .transpose()?,
        };
        Ok(Term::new(filled, ()))
    }
}
