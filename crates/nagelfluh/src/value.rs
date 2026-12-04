//! The seam between evaluation and lowering: what lowering sees of a value a program gave on
//! unknowns. A value is a number, a tuple of values, an input (an unknown number, by identity),
//! a handle (an unknown value of a base type the language cannot look into, by identity), a
//! computed node (a primitive on values, maybe one component of a vector result, maybe one value
//! of such a base type), a number of
//! the final state of a loop, a knob, a filtered signal read at a time, a function a primitive
//! was given, or something lowering
//! does not take, said as printed. The residual program sees values only
//! through this module; a different kernel provides the same `Value` and `View`.

use std::{ops::Range, sync::Arc};

use crate::kernel::{
    Boxed, Builtin, Closure, Computed, Filter, FilterFunction, Filtered, Iterate, Knob, Literal,
    LoopOutput, Named, Number, OpaqueType, Opened, Primitive, Term, Text, Unknown, alternatives,
    num_type,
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
    /// One value of a base type the language cannot look into (a whole-track value), not known
    /// until the program runs, by the identity of its unknown.
    Handle(u64),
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
    /// A number the user turns, written at `span` with `value`, and the settings of its control
    /// as written.
    Knob {
        span: Range<usize>,
        value: f32,
        settings: Vec<(String, Setting)>,
    },
    /// A filtered signal read at `time`. `signal_id` is the same for every read of one filtered
    /// signal while it is alive; `signal` is the signal's value at the input `signal_time`.
    Filtered {
        signal_id: usize,
        filter: Arc<dyn Filter>,
        parameters: Vec<Value>,
        signal: Value,
        signal_time: u64,
        time: Value,
    },
    /// A function a primitive was given, as its value on the inputs `inputs`, one number each.
    Opened {
        value: Value,
        inputs: Vec<u64>,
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

/// A setting of a knob's control as written: a number or a text.
#[derive(Clone, Debug, PartialEq)]
pub enum Setting {
    Number(f32),
    Text(String),
    /// Anything else, as printed.
    Other(String),
}

/// The labelled settings of a record of literals, in order.
fn settings_of(record: &Term) -> Vec<(String, Setting)> {
    let words = alternatives(record);
    let Some(word) = words.first() else {
        return Vec::new();
    };
    word.iter()
        .filter_map(|atom| {
            let (Boxed, content) = atom.get::<Boxed>()?;
            let [label, value] = content.as_slice() else {
                return None;
            };
            let (named, ()) = label.get::<Named>()?;
            Some((named.name.to_string(), setting_of(value)))
        })
        .collect()
}

fn setting_of(value: &Term) -> Setting {
    if let Some((literal, ())) = value.get::<Literal<Number>>() {
        return Setting::Number(literal.value.0 as f32);
    }
    if let Some((literal, ())) = value.get::<Literal<Text>>() {
        return Setting::Text(literal.value.0.to_string());
    }
    Setting::Other(value.to_string())
}

fn atom_view(atom: Term) -> View {
    if let Some((knob, ())) = atom.get::<Knob>() {
        return View::Knob {
            span: knob.span.clone(),
            value: knob.value as f32,
            settings: settings_of(&knob.settings),
        };
    }
    if let Some((filtered, children)) = atom.get::<Filtered>() {
        let [parameters, signal, fresh, time] = children;
        let parameters = alternatives(parameters).into_iter().flatten().map(Value);
        let signal_time = fresh.get::<Unknown>().map_or(0, |(u, ())| u.identity);
        return View::Filtered {
            signal_id: signal.address(),
            filter: filtered.filter.clone(),
            parameters: parameters.collect(),
            signal: Value(signal.clone()),
            signal_time,
            time: Value(time.clone()),
        };
    }
    if let Some((Opened, children)) = atom.get::<Opened>() {
        let (value, inputs) = Opened::parts(children);
        return View::Opened {
            value: Value(value),
            inputs,
        };
    }
    if let Some((literal, ())) = atom.get::<Literal<Number>>() {
        return View::Number(literal.value.0 as f32);
    }
    if let Some((unknown, ())) = atom.get::<Unknown>() {
        if unknown.type_atom == num_type(1) {
            return View::Input(unknown.identity);
        }
        if unknown.type_atom.get::<OpaqueType>().is_some() {
            return View::Handle(unknown.identity);
        }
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
        || atom.get::<Iterate>().is_some()
        || atom.get::<FilterFunction>().is_some();
    if function {
        return View::Function(atom.to_string());
    }
    View::Other(atom.to_string())
}
