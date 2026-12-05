//! WGSL for the pixel stage: one self-contained function from the pixel inputs to a distance,
//! and the declaration of the struct of uniforms it reads, which the frame stage fills. Every
//! pixel node is one `let`, so a shared node is computed once; a loop is a `for` with a named
//! bound and one `var` per number of its state. How the text is spliced into a shader is the
//! caller's business. `Functions` holds the functions a program's constants are given, as the
//! module interface carries them. Knows the residual program, not the renderer. Over 300 lines: the emitter
//! of every op and of loops, which share one naming of nodes.

use std::{collections::HashMap, fmt::Write, sync::Arc};

use nagelfluh_module::{Function, Member, Value};

use crate::{
    builtin::{wgsl_int_of, wgsl_of},
    eval::Values,
    residual::{
        Node, NodeId, Op, Parameter, Program, Residual, Scalar, Stage, wgsl_int_type, wgsl_type,
    },
};

const AXES: [&str; 4] = ["x", "y", "z", "w"];

/// A field of the uniform struct, fed by a frame- or track-stage node.
#[derive(Clone, Debug, PartialEq)]
pub struct Uniform {
    pub name: String,
    /// Number of components: 1 is `f32`/`i32`, 2 to 4 are `vecN<f32>`/`vecN<i32>`.
    pub width: usize,
    pub scalar: Scalar,
    pub node: NodeId,
    /// Offset in the uniform buffer, by WGSL's layout rules.
    pub offset_bytes: usize,
}

/// The emitted text and what it expects.
#[derive(Clone, Debug)]
pub struct Shader {
    /// The struct declaration followed by the function
    /// `fn <function>(<parameters>, u: <struct>) -> f32`.
    pub text: String,
    pub uniforms: Vec<Uniform>,
    /// Size of the uniform buffer, a multiple of 16.
    pub size_bytes: usize,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum EmitError {
    #[error("value of size {width} has no WGSL type")]
    Width { width: usize, node: NodeId },
    #[error("{what} has no WGSL")]
    NoWgsl { what: String, node: NodeId },
}

impl Shader {
    /// The uniform buffer for one frame, in 32-bit words, from the values of the frame stage.
    pub fn pack(&self, frame: &Values) -> Vec<f32> {
        let mut words = vec![0.0; self.size_bytes / 4];
        for uniform in &self.uniforms {
            let start = uniform.offset_bytes / 4;
            match uniform.scalar {
                Scalar::Float => {
                    words[start..start + uniform.width].copy_from_slice(&frame[uniform.node]);
                }
                Scalar::Int => {
                    for (dst, &v) in words[start..start + uniform.width]
                        .iter_mut()
                        .zip(&frame[uniform.node])
                    {
                        *dst = f32::from_bits((v.round() as i32) as u32);
                    }
                }
            }
        }
        words
    }
}

/// The WGSL of a scene's distance, as a function named `function` taking the pixel parameters
/// and a struct named `uniform_struct`.
pub fn emit(
    residual: &Residual,
    function: &str,
    uniform_struct: &str,
) -> Result<Shader, EmitError> {
    let program = &residual.program;
    let parameters = &residual.parameters;
    emit_result(
        program,
        program.result,
        parameters,
        function,
        uniform_struct,
    )
}

/// The WGSL of `Program::functions[index]`, a function a primitive is given, named `function`,
/// taking its parameters and a struct named `uniform_struct`.
pub fn emit_function(
    program: &Program,
    index: usize,
    function: &str,
    uniform_struct: &str,
) -> Result<Shader, EmitError> {
    let of = &program.functions[index];
    emit_result(program, of.result, &of.parameters, function, uniform_struct)
}

/// The functions of a program as its constants receive them: each emitted once, its uniforms
/// packed per frame.
#[derive(Clone, Debug, Default)]
pub struct Functions {
    emitted: Vec<Emitted>,
}

/// One function emitted: its shader and its text and names as shared strings.
#[derive(Clone, Debug)]
struct Emitted {
    shader: Shader,
    wgsl: Arc<str>,
    name: Arc<str>,
    uniform_struct: Arc<str>,
    members: Arc<[Member]>,
}

impl Functions {
    /// Every function of `program`, emitted as `function_<i>` over the struct `Uniforms<i>`.
    pub fn of(program: &Program) -> Result<Functions, EmitError> {
        let emitted = (0..program.functions.len())
            .map(|index| {
                let name = format!("function_{index}");
                let uniform_struct = format!("Uniforms{index}");
                let shader = emit_function(program, index, &name, &uniform_struct)?;
                let members = shader.uniforms.iter().map(|uniform| Member {
                    components: uniform.width,
                    first_word: uniform.offset_bytes / 4,
                });
                Ok(Emitted {
                    members: members.collect(),
                    wgsl: shader.text.as_str().into(),
                    shader,
                    name: name.into(),
                    uniform_struct: uniform_struct.into(),
                })
            })
            .collect::<Result<_, EmitError>>()?;
        Ok(Functions { emitted })
    }

    /// Function `index` with the uniforms of `frame`.
    pub fn value(&self, index: usize, frame: &Values) -> Option<Value> {
        let emitted = self.emitted.get(index)?;
        Some(Value::Function(Function {
            wgsl: emitted.wgsl.clone(),
            name: emitted.name.clone(),
            uniform_struct: emitted.uniform_struct.clone(),
            members: emitted.members.clone(),
            uniforms: emitted.shader.pack(frame),
        }))
    }
}

/// The function computing the node `result` from `parameters` and the uniforms it reads; only
/// the pixel nodes `result` depends on are emitted.
fn emit_result(
    program: &Program,
    result: NodeId,
    parameters: &[Parameter],
    function: &str,
    uniform_struct: &str,
) -> Result<Shader, EmitError> {
    let live = live(program, result);
    let (uniforms, size_bytes) = layout(program, result, &live);
    let mut emitter = Emitter {
        program,
        scopes: program.scopes(),
        live,
        uniform_of: uniforms.iter().map(|u| (u.node, u.name.clone())).collect(),
        body: String::new(),
        depth: 1,
    };
    emitter.block(None)?;
    let value = emitter.expr_as(result, Scalar::Float)?;
    let mut signature = String::new();
    for parameter in parameters {
        let ty = wgsl_type(parameter.width).unwrap_or("f32");
        let _ = write!(signature, "{}: {ty}, ", parameter.name);
    }
    let node = &program.nodes[result];
    let ty = wgsl_type(node.width).ok_or_else(|| width_error(result, node))?;
    let text = format!(
        "{}\nfn {function}({signature}u: {uniform_struct}) -> {ty} {{\n{}    return {value};\n}}\n",
        declaration(uniform_struct, &uniforms),
        emitter.body,
    );
    Ok(Shader {
        text,
        uniforms,
        size_bytes,
    })
}

/// Whether each node is one `result` depends on, through children and the bodies of loops.
fn live(program: &Program, result: NodeId) -> Vec<bool> {
    let mut live = vec![false; program.nodes.len()];
    let mut pending = vec![result];
    while let Some(id) = pending.pop() {
        if std::mem::replace(&mut live[id], true) {
            continue;
        }
        let node = &program.nodes[id];
        pending.extend(&node.children);
        if let Op::Iterate(loop_index) = node.op {
            let of = &program.loops[loop_index];
            pending.extend(of.state.iter().chain(&of.next));
        }
    }
    live
}

/// The frame- and track-stage nodes the live pixel nodes read, with their offsets, and the
/// buffer size.
fn layout(program: &Program, result: NodeId, live: &[bool]) -> (Vec<Uniform>, usize) {
    let is_uniform = |id: NodeId| matches!(program.nodes[id].stage, Stage::Track | Stage::Frame);
    let mut fed: Vec<NodeId> = program
        .nodes
        .iter()
        .zip(live)
        .filter(|(n, live)| **live && n.stage == Stage::Pixel)
        .flat_map(|(n, _)| n.children.iter().copied())
        .chain([result])
        .filter(|&c| is_uniform(c))
        .collect();
    fed.sort_unstable();
    fed.dedup();

    let mut offset: usize = 0;
    let uniforms: Vec<Uniform> = fed
        .into_iter()
        .enumerate()
        .map(|(k, node)| {
            let width = program.nodes[node].width;
            let scalar = program.nodes[node].scalar;
            // f32/i32 aligns to 4 bytes, vec2 to 8, vec3 and vec4 to 16.
            let align = match width {
                1 => 4,
                2 => 8,
                _ => 16,
            };
            offset = offset.next_multiple_of(align);
            let uniform = Uniform {
                name: format!("u{k}"),
                width,
                scalar,
                node,
                offset_bytes: offset,
            };
            offset += 4 * width;
            uniform
        })
        .collect();
    (uniforms, offset.max(4).next_multiple_of(16))
}

fn declaration(name: &str, uniforms: &[Uniform]) -> String {
    let mut text = format!("struct {name} {{\n");
    for u in uniforms {
        let ty = match u.scalar {
            Scalar::Float => wgsl_type(u.width).unwrap_or("f32"),
            Scalar::Int => wgsl_int_type(u.width).unwrap_or("i32"),
        };
        let _ = writeln!(text, "    {}: {ty},", u.name);
    }
    // WGSL has no empty structs.
    if uniforms.is_empty() {
        text.push_str("    unused: f32,\n");
    }
    text.push_str("}\n");
    text
}

struct Emitter<'p> {
    program: &'p Program,
    scopes: Vec<Option<usize>>,
    /// The nodes the emitted function depends on.
    live: Vec<bool>,
    uniform_of: HashMap<NodeId, String>,
    body: String,
    /// Indentation of the next line, in levels.
    depth: usize,
}

impl Emitter<'_> {
    fn line(&mut self, text: &str) {
        let _ = writeln!(self.body, "{}{text}", "    ".repeat(self.depth));
    }

    /// The pixel nodes of a loop body, or of the function outside every loop, in order.
    fn block(&mut self, scope: Option<usize>) -> Result<(), EmitError> {
        for (id, node) in self.program.nodes.iter().enumerate() {
            if node.stage == Stage::Pixel && self.live[id] && self.scopes[id] == scope {
                self.statement(id, node)?;
            }
        }
        Ok(())
    }

    /// A loop with a named upper bound; its state is one `var` per number.
    fn emit_loop(&mut self, loop_index: usize, node: &Node) -> Result<(), EmitError> {
        let state = |c: usize| format!("l{loop_index}_s{c}");
        for (c, &initial) in node.children[1..].iter().enumerate() {
            let initial = self.expr_as(initial, Scalar::Float)?;
            self.line(&format!("var {}: f32 = {initial};", state(c)));
        }
        let count_id = node.children[0];
        if self.program.nodes[count_id].scalar == Scalar::Int {
            let count = self.expr_as(count_id, Scalar::Int)?;
            self.line(&format!("let l{loop_index}_count: i32 = {count};"));
            self.line(&format!(
                "let l{loop_index}_whole = l{loop_index}_count >= 0;"
            ));
        } else {
            let count = self.expr_as(count_id, Scalar::Float)?;
            self.line(&format!("let l{loop_index}_c = {count};"));
            self.line(&format!(
                "let l{loop_index}_whole = l{loop_index}_c >= 0.0 && fract(l{loop_index}_c) == 0.0;"
            ));
            self.line(&format!("let l{loop_index}_count = i32(l{loop_index}_c);"));
        }
        let i = format!("l{loop_index}_i");
        self.line(&format!(
            "for (var {i} = 0; {i} < l{loop_index}_count; {i}++) {{"
        ));
        self.depth += 1;
        self.block(Some(loop_index))?;
        let next: Vec<String> = self.program.loops[loop_index]
            .next
            .iter()
            .map(|&n| self.expr_as(n, Scalar::Float))
            .collect::<Result<_, _>>()?;
        for (c, value) in next.iter().enumerate() {
            self.line(&format!("let l{loop_index}_n{c} = {value};"));
        }
        for c in 0..next.len() {
            self.line(&format!("{} = l{loop_index}_n{c};", state(c)));
        }
        self.depth -= 1;
        self.line("}");
        // A count that is not a whole number of at least 0 is an error: the state is NaN.
        for c in 0..next.len() {
            let name = state(c);
            let nan = literal(f32::NAN);
            self.line(&format!(
                "{name} = select({nan}, {name}, l{loop_index}_whole);"
            ));
        }
        Ok(())
    }

    fn statement(&mut self, id: NodeId, node: &Node) -> Result<(), EmitError> {
        let value = match &node.op {
            Op::Input(_) | Op::LoopState { .. } => return Ok(()),
            Op::Iterate(loop_index) => return self.emit_loop(*loop_index, node),
            Op::Component(_) if self.reads_state(node) => return Ok(()),
            Op::Tuple => self.vector_as(id, node, node.scalar)?,
            Op::Primitive(primitive) => {
                let (template, arg_scalar, wrap_int) = if node.scalar == Scalar::Int {
                    if primitive.returns_int() {
                        match wgsl_int_of(primitive.as_ref()) {
                            Some(t) => (Some(t), Scalar::Float, false),
                            None => (wgsl_of(primitive.as_ref()), Scalar::Float, true),
                        }
                    } else {
                        (
                            wgsl_int_of(primitive.as_ref()).or_else(|| wgsl_of(primitive.as_ref())),
                            Scalar::Int,
                            false,
                        )
                    }
                } else {
                    (wgsl_of(primitive.as_ref()), Scalar::Float, false)
                };
                let Some(template) = template else {
                    let what = primitive.name().to_owned();
                    return Err(EmitError::NoWgsl { what, node: id });
                };
                let mut text = template.to_string();
                for (k, &child) in node.children.iter().enumerate() {
                    text = text.replace(&format!("{{{k}}}"), &self.expr_as(child, arg_scalar)?);
                }
                if wrap_int {
                    let ty = node.wgsl_type().ok_or_else(|| width_error(id, node))?;
                    format!("{ty}({text})")
                } else {
                    text
                }
            }
            Op::Component(i) => format!("{}.{}", self.expr(node.children[0])?, AXES[*i]),
            Op::Constant(_)
            | Op::Feature(_)
            | Op::Filtered(_)
            | Op::Knob { .. }
            | Op::SignalTime
            | Op::Handle(_)
            | Op::Function(_) => {
                let what = format!("{:?}", node.op);
                return Err(EmitError::NoWgsl { what, node: id });
            }
        };
        let ty = node.wgsl_type().ok_or_else(|| width_error(id, node))?;
        self.line(&format!("let n{id}: {ty} = {value};"));
        Ok(())
    }

    /// How a node is read where it is used, coerced to `want` when `Int` meets `Float`.
    fn expr_as(&self, id: NodeId, want: Scalar) -> Result<String, EmitError> {
        let node = &self.program.nodes[id];
        if node.stage == Stage::Constant {
            return self.constant_as(id, node, want);
        }
        let raw = self.expr(id)?;
        if node.scalar == want {
            return Ok(raw);
        }
        let ty = match want {
            Scalar::Float => wgsl_type(node.width),
            Scalar::Int => wgsl_int_type(node.width),
        }
        .ok_or_else(|| width_error(id, node))?;
        Ok(format!("{ty}({raw})"))
    }

    /// How a node is read where it is used.
    fn expr(&self, id: NodeId) -> Result<String, EmitError> {
        let node = &self.program.nodes[id];
        match node.stage {
            Stage::Constant => self.constant_as(id, node, node.scalar),
            Stage::Track | Stage::Frame => Ok(format!("u.{}", self.uniform_of[&id])),
            Stage::Pixel => Ok(match &node.op {
                Op::Input(input) if input.width == 1 => input.name.to_string(),
                Op::Input(input) => format!("{}.{}", input.name, AXES[input.component]),
                Op::LoopState {
                    loop_index,
                    component,
                } => format!("l{loop_index}_s{component}"),
                Op::Component(i) if self.reads_state(node) => {
                    let Op::Iterate(loop_index) = self.program.nodes[node.children[0]].op else {
                        return Err(width_error(id, node));
                    };
                    format!("l{loop_index}_s{i}")
                }
                _ => format!("n{id}"),
            }),
        }
    }

    /// A number of a loop's final state is its state variable: it needs no `let`.
    fn reads_state(&self, node: &Node) -> bool {
        matches!(node.op, Op::Component(_))
            && matches!(self.program.nodes[node.children[0]].op, Op::Iterate(_))
    }

    fn constant_as(&self, id: NodeId, node: &Node, want: Scalar) -> Result<String, EmitError> {
        match &node.op {
            Op::Constant(x) => Ok(match want {
                Scalar::Float => literal(*x),
                Scalar::Int => int_literal(*x as i32),
            }),
            Op::Tuple => self.vector_as(id, node, want),
            _ => Err(EmitError::NoWgsl {
                what: format!("{:?}", node.op),
                node: id,
            }),
        }
    }

    fn vector_as(&self, id: NodeId, node: &Node, want: Scalar) -> Result<String, EmitError> {
        if !(2..=4).contains(&node.width) {
            return Err(width_error(id, node));
        }
        let elements: Vec<String> = node
            .children
            .iter()
            .map(|&c| self.expr_as(c, want))
            .collect::<Result<_, _>>()?;
        let elem = match want {
            Scalar::Float => "f32",
            Scalar::Int => "i32",
        };
        Ok(format!(
            "vec{}<{elem}>({})",
            node.width,
            elements.join(", ")
        ))
    }
}

fn int_literal(x: i32) -> String {
    if x < 0 {
        format!("({x}i)")
    } else {
        format!("{x}i")
    }
}

fn width_error(node: NodeId, of: &Node) -> EmitError {
    EmitError::Width {
        width: of.width,
        node,
    }
}

/// An f32 literal; WGSL has none for infinities and NaN, so those are bit patterns.
fn literal(x: f32) -> String {
    if x.is_nan() {
        return "bitcast<f32>(0x7fc00000u)".into();
    }
    if x.is_infinite() {
        return format!("bitcast<f32>({:#x}u)", x.to_bits());
    }
    let text = format!("{x:?}");
    if x < 0.0 { format!("({text})") } else { text }
}
