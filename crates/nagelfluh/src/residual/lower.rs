//! From a value to the residual program: one walk over the value, fused with hash-consing,
//! widths and staging. Sees values only through `crate::value`. A shared value is lowered once
//! (remembered by its id), and nodes are hash-consed by their op and children, so two equal
//! computed nodes built apart become one node without comparing them deeply: the walk is linear
//! in the number of distinct values.

use std::{collections::HashMap, sync::Arc};

use super::{Input, LowerError, Node, NodeId, Op, Program, Stage};
use crate::{
    kernel::{Primitive, deep},
    value::{Value, View},
};

/// An input's component and the stage its numbers are known at, by the unknown's identity.
#[derive(Clone, Debug)]
pub struct Bound {
    pub input: Input,
    pub stage: Stage,
}

/// The program of `value`, its inputs bound by `inputs`.
pub fn lower(value: &Value, inputs: &HashMap<u64, Bound>) -> Result<Program, LowerError> {
    let mut lowering = Lowering {
        inputs,
        nodes: Vec::new(),
        by_id: HashMap::new(),
        by_structure: HashMap::new(),
        alive: Vec::new(),
    };
    let result = lowering.lower(value)?;
    Ok(Program {
        nodes: lowering.nodes,
        result,
    })
}

/// The part of a node that is not its children, for hash-consing.
#[derive(Hash, PartialEq, Eq, Clone, Debug)]
enum Key {
    Constant(u32),
    Input(Input),
    Primitive(String),
    Tuple,
    Component(usize),
}

fn key(op: &Op) -> Key {
    match op {
        Op::Constant(x) => Key::Constant(x.to_bits()),
        Op::Input(input) => Key::Input(input.clone()),
        Op::Primitive(primitive) => Key::Primitive(primitive.name().to_owned()),
        Op::Tuple => Key::Tuple,
        Op::Component(i) => Key::Component(*i),
    }
}

struct Lowering<'i> {
    inputs: &'i HashMap<u64, Bound>,
    nodes: Vec<Node>,
    by_id: HashMap<usize, NodeId>,
    by_structure: HashMap<(Key, Vec<NodeId>), NodeId>,
    /// Every value remembered by id, kept alive so no id is reused.
    alive: Vec<Value>,
}

impl Lowering<'_> {
    fn lower(&mut self, value: &Value) -> Result<NodeId, LowerError> {
        if let Some(&id) = self.by_id.get(&value.id()) {
            return Ok(id);
        }
        let id = deep(|| self.lower_view(value))?;
        self.by_id.insert(value.id(), id);
        self.alive.push(value.clone());
        Ok(id)
    }

    fn lower_view(&mut self, value: &Value) -> Result<NodeId, LowerError> {
        match value.view() {
            View::Number(x) => Ok(self.push(Op::Constant(x), vec![], 1, Stage::Constant)),
            View::Input(identity) => self.lower_input(identity),
            View::Tuple(atoms) => self.lower_tuple(&atoms, value),
            View::Computed {
                primitive,
                arguments,
                component,
            } => self.lower_computed(primitive, &arguments, component),
            View::Function(found) => Err(LowerError::Function { found }),
            View::Sum(found) => Err(LowerError::Sum { found }),
            View::Other(found) => Err(LowerError::NotANumber { found }),
        }
    }

    /// Adds a node, or finds the one with the same op and children.
    fn push(&mut self, op: Op, children: Vec<NodeId>, width: usize, stage: Stage) -> NodeId {
        let structure = (key(&op), children);
        if let Some(&id) = self.by_structure.get(&structure) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(Node {
            op,
            children: structure.1.clone(),
            width,
            stage,
        });
        self.by_structure.insert(structure, id);
        id
    }

    /// The latest stage among the children, `Constant` for none.
    fn stage_of(&self, children: &[NodeId]) -> Stage {
        children
            .iter()
            .map(|&c| self.nodes[c].stage)
            .max()
            .unwrap_or(Stage::Constant)
    }

    fn lower_input(&mut self, identity: u64) -> Result<NodeId, LowerError> {
        let bound = self
            .inputs
            .get(&identity)
            .ok_or(LowerError::Unbound { identity })?;
        let Bound { input, stage } = bound.clone();
        Ok(self.push(Op::Input(input), vec![], 1, stage))
    }

    fn lower_tuple(&mut self, atoms: &[Value], value: &Value) -> Result<NodeId, LowerError> {
        if atoms.is_empty() {
            let found = value.describe();
            return Err(LowerError::NotANumber { found });
        }
        let children = atoms
            .iter()
            .map(|a| self.lower(a))
            .collect::<Result<Vec<_>, _>>()?;
        let stage = self.stage_of(&children);
        Ok(self.push(Op::Tuple, children.clone(), children.len(), stage))
    }

    /// The node of the primitive on its arguments, and of the component taken from it.
    fn lower_computed(
        &mut self,
        primitive: Arc<dyn Primitive>,
        arguments: &[Value],
        component: Option<usize>,
    ) -> Result<NodeId, LowerError> {
        let children = arguments
            .iter()
            .map(|a| self.lower(a))
            .collect::<Result<Vec<_>, _>>()?;
        let widths: Vec<usize> = children.iter().map(|&c| self.nodes[c].width).collect();
        let width = primitive
            .result_width(&widths)
            .ok_or_else(|| LowerError::Mismatch {
                primitive: primitive.name().to_owned(),
                widths,
            })?;
        let stage = self.stage_of(&children);
        let whole = self.push(Op::Primitive(primitive), children, width, stage);
        Ok(match component {
            Some(k) if width > 1 => self.push(Op::Component(k), vec![whole], 1, stage),
            _ => whole,
        })
    }
}
