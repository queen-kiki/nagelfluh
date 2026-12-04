//! The seam between evaluation and lowering: what lowering sees of a value a program gave on
//! unknowns. A value is a number, a tuple of values, an input (an unknown number, by identity),
//! a computed node (a primitive on values, maybe one component of a vector result), a number of
//! the final state of a loop, or
//! something lowering does not take, said as printed. The residual program sees values only
//! through this module; a different kernel provides the same `Value` and `View`.

use std::sync::Arc;

use crate::kernel::{
    Builtin, Closure, Computed, Iterate, Literal, LoopOutput, Number, Primitive, Term, Unknown,
    alternatives, num_type,
};

/// A value: a normal form of the kernel. Cheap to clone; shared by reference.
#[derive(Clone, Debug)]
pub struct Value(Term);

/// What a value is.
#[derive(Debug)]
pub enum View {
    Number(f32),
    /// The atoms of a tuple that is not one atom; `()` has none.
    Tuple(Vec<Value>),
    /// A number not known until the program runs, by the identity of its unknown.
    Input(u64),
    /// A primitive applied to values of which one is not known; `component` picks one number
    /// of a wider result.
    Computed {
        primitive: Arc<dyn Primitive>,
        arguments: Vec<Value>,
        component: Option<usize>,
    },
    /// Number `component` of the final state of a loop whose count is not known yet. `loop_id`
    /// is the same for every output of one loop while it is alive; `next` is the state after
    /// one step from the inputs `state`, one number each.
    Loop {
        loop_id: usize,
        component: usize,
        count: Value,
        initial: Vec<Value>,
        next: Vec<Value>,
        state: Vec<u64>,
    },
    /// A function, as printed: a closure, or a builtin short of arguments.
    Function(String),
    /// More than one alternative, as printed.
    Sum(String),
    /// Anything else, as printed: a name, a text, a box, a type, an unknown that is not a number.
    Other(String),
}

impl Value {
    pub fn new(term: Term) -> Value {
        Value(term)
    }

    /// Identifies the value while it is alive: equal for the same shared value.
    pub fn id(&self) -> usize {
        self.0.address()
    }

    /// The value as printed.
    pub fn describe(&self) -> String {
        self.0.to_string()
    }

    pub fn view(&self) -> View {
        let mut words = alternatives(&self.0);
        match words.len() {
            1 => {}
            _ => return View::Sum(self.describe()),
        }
        let mut atoms = words.remove(0);
        match atoms.len() {
            1 => atom_view(atoms.remove(0)),
            _ => View::Tuple(atoms.into_iter().map(Value).collect()),
        }
    }
}

fn atom_view(atom: Term) -> View {
    if let Some((literal, ())) = atom.get::<Literal<Number>>() {
        return View::Number(literal.value.0 as f32);
    }
    if let Some((unknown, ())) = atom.get::<Unknown>()
        && unknown.type_atom == num_type(1)
    {
        return View::Input(unknown.identity);
    }
    if let Some((computed, arguments)) = atom.get::<Computed>() {
        return View::Computed {
            primitive: computed.primitive.clone(),
            arguments: arguments.iter().cloned().map(Value).collect(),
            component: computed.component,
        };
    }
    if let Some((output, children)) = atom.get::<LoopOutput>() {
        let parts = LoopOutput::parts(children);
        let values = |terms: Vec<Term>| terms.into_iter().map(Value).collect();
        return View::Loop {
            loop_id: parts.body.address(),
            component: output.component,
            count: Value(parts.count),
            initial: values(parts.initial),
            next: values(parts.next),
            state: parts.state,
        };
    }
    let function = atom.get::<Closure>().is_some()
        || atom.get::<Builtin>().is_some()
        || atom.get::<Iterate>().is_some();
    if function {
        return View::Function(atom.to_string());
    }
    View::Other(atom.to_string())
}
