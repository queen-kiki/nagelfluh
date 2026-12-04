//! WGSL for the pixel stage: one self-contained function from a position to a distance, and the
//! declaration of the struct of uniforms it reads, which the frame stage fills. Every pixel
//! node is one `let`, so a shared node is computed once. How the text is spliced into a shader
//! is the caller's business. Knows the residual program, not the renderer.
//! Over 300 lines: the emitter of every op and of loops, which share one naming of nodes.

use std::{collections::HashMap, fmt::Write, ops::Range};

use crate::{
    eval::Values,
    given::{Role, component_name},
    residual::{Node, NodeId, Op, Program, Residual, Stage, wgsl_type},
};

const AXES: [&str; 4] = ["x", "y", "z", "w"];

/// A field of the uniform struct, fed by a frame-stage node.
#[derive(Clone, Debug, PartialEq)]
pub struct Uniform {
    pub name: String,
    /// Number of components: 1 is `f32`, 2 to 4 are `vecN<f32>`.
    pub width: usize,
    pub node: NodeId,
    /// Offset in the uniform buffer, by WGSL's layout rules.
    pub offset_bytes: usize,
    /// Where in the source the node was written, as far as it is known.
    pub span: Option<Range<usize>>,
}

/// The emitted text and what it expects.
#[derive(Clone, Debug)]
pub struct Shader {
    /// The struct declaration followed by the function
    /// `fn <function>(p: vec3<f32>, u: <struct>) -> f32`.
    pub text: String,
    pub uniforms: Vec<Uniform>,
    /// Size of the uniform buffer, a multiple of 16.
    pub size_bytes: usize,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum EmitError {
    #[error("value of size {width} has no WGSL type")]
    Width {
        width: usize,
        node: NodeId,
        span: Option<Range<usize>>,
    },
    #[error("{what} cannot be computed per pixel")]
    NotPerPixel {
        what: String,
        node: NodeId,
        span: Option<Range<usize>>,
    },
}

impl Shader {
    /// The uniform buffer for one frame, in 32-bit words, from the values of the frame stage.
    pub fn pack(&self, frame: &Values) -> Vec<f32> {
        let mut words = vec![0.0; self.size_bytes / 4];
        for uniform in &self.uniforms {
            let start = uniform.offset_bytes / 4;
            words[start..start + uniform.width].copy_from_slice(&frame[uniform.node]);
        }
        words
    }
}

/// The WGSL of a scene's distance, as a function named `function` taking a struct named
/// `uniform_struct`.
pub fn emit(
    residual: &Residual,
    function: &str,
    uniform_struct: &str,
) -> Result<Shader, EmitError> {
    let program = &residual.program;
    let (uniforms, size_bytes) = layout(program);
    let mut emitter = Emitter {
        program,
        scopes: program.scopes(),
        uniform_of: uniforms.iter().map(|u| (u.node, u.name.clone())).collect(),
        body: String::new(),
        depth: 1,
    };
    emitter.block(None)?;
    let result = emitter.expr(program.result)?;
    let text = format!(
        "{}{}\nfn {function}(p: vec3<f32>, u: {uniform_struct}) -> f32 {{\n{}    return {result};\n}}\n",
        helpers(program),
        declaration(uniform_struct, &uniforms),
        emitter.body,
    );
    Ok(Shader {
        text,
        uniforms,
        size_bytes,
    })
}

/// The WGSL helpers of the builtins the pixel stage uses, each once.
fn helpers(program: &Program) -> String {
    let mut helpers: Vec<&str> = Vec::new();
    for node in program.nodes.iter().filter(|n| n.stage == Stage::Pixel) {
        if let Op::Builtin(builtin) = &node.op
            && let Some(helper) = builtin.wgsl_helper()
            && !helpers.contains(&helper)
        {
            helpers.push(helper);
        }
    }
    helpers.iter().map(|h| format!("{h}\n")).collect()
}

/// The frame-stage nodes the pixel stage reads, with their offsets, and the buffer size.
fn layout(program: &Program) -> (Vec<Uniform>, usize) {
    let is_uniform = |id: NodeId| matches!(program.nodes[id].stage, Stage::Track | Stage::Frame);
    let mut fed: Vec<NodeId> = program
        .nodes
        .iter()
        .filter(|n| n.stage == Stage::Pixel)
        .flat_map(|n| n.children.iter().copied())
        .chain([program.result])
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
            // f32 aligns to 4 bytes, vec2 to 8, vec3 and vec4 to 16.
            let align = match width {
                1 => 4,
                2 => 8,
                _ => 16,
            };
            offset = offset.next_multiple_of(align);
            let uniform = Uniform {
                name: format!("u{k}"),
                width,
                node,
                offset_bytes: offset,
                span: program.nodes[node].span.clone(),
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
        let _ = writeln!(
            text,
            "    {}: {},",
            u.name,
            wgsl_type(u.width).unwrap_or("f32")
        );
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
    uniform_of: HashMap<NodeId, String>,
    body: String,
    depth: usize,
}

impl Emitter<'_> {
    fn line(&mut self, text: &str) {
        let _ = writeln!(self.body, "{}{text}", "    ".repeat(self.depth));
    }

    /// The pixel nodes of a loop body, or of the function outside every loop, in order.
    fn block(&mut self, scope: Option<usize>) -> Result<(), EmitError> {
        for (id, node) in self.program.nodes.iter().enumerate() {
            if node.stage == Stage::Pixel && self.scopes[id] == scope {
                self.statement(id, node)?;
            }
        }
        Ok(())
    }

    fn statement(&mut self, id: NodeId, node: &Node) -> Result<(), EmitError> {
        let value = match &node.op {
            Op::Given(_) => return Ok(()),
            Op::Iterate(loop_index) => return self.emit_loop(*loop_index, node),
            Op::Tuple if node.width > 4 || self.reads_state(node) => return Ok(()),
            Op::Tuple => self.vector(node.width, &node.children)?,
            Op::Builtin(builtin) => {
                let Some(template) = builtin.wgsl() else {
                    let what = builtin.name.clone();
                    return Err(EmitError::NotPerPixel {
                        what,
                        node: id,
                        span: node.span.clone(),
                    });
                };
                let mut text = template.to_string();
                for (k, &child) in node.children.iter().enumerate() {
                    let mut argument = self.expr(child)?;
                    if builtin.is_componentwise()
                        && node.width > 1
                        && self.program.nodes[child].width == 1
                    {
                        argument = format!("vec{}<f32>({argument})", node.width);
                    }
                    text = text.replace(&format!("{{{k}}}"), &argument);
                }
                text
            }
            Op::Component(_) if self.reads_state(node) => return Ok(()),
            Op::Component(i) => format!("{}.{}", self.expr(node.children[0])?, AXES[*i]),
            Op::Constant(_) | Op::Sample(_) | Op::Filtered(_) | Op::Handle(_) | Op::Knob { .. } => {
                let what = format!("{:?}", node.op);
                return Err(EmitError::NotPerPixel {
                    what,
                    node: id,
                    span: node.span.clone(),
                });
            }
        };
        let ty = node.wgsl_type().ok_or_else(|| width_error(id, node))?;
        self.line(&format!("let n{id}: {ty} = {value};"));
        Ok(())
    }

    /// A loop with a named upper bound; its state is one `var` per component.
    fn emit_loop(&mut self, loop_index: usize, node: &Node) -> Result<(), EmitError> {
        let state = |c: usize| format!("l{loop_index}_s{c}");
        for (c, &init) in node.children[1..].iter().enumerate() {
            let init = self.expr(init)?;
            self.line(&format!("var {}: f32 = {init};", state(c)));
        }
        let count = self.expr(node.children[0])?;
        self.line(&format!("let l{loop_index}_count = i32({count});"));
        let i = format!("l{loop_index}_i");
        self.line(&format!(
            "for (var {i} = 0; {i} < l{loop_index}_count; {i}++) {{"
        ));
        self.depth += 1;
        self.block(Some(loop_index))?;
        let next = &self.program.loops[loop_index].next;
        let next: Vec<String> = next
            .iter()
            .map(|&n| self.expr(n))
            .collect::<Result<_, _>>()?;
        for (c, value) in next.iter().enumerate() {
            self.line(&format!("let l{loop_index}_n{c} = {value};"));
        }
        for c in 0..next.len() {
            self.line(&format!("{} = l{loop_index}_n{c};", state(c)));
        }
        self.depth -= 1;
        self.line("}");
        Ok(())
    }

    /// How a node is read where it is used.
    fn expr(&self, id: NodeId) -> Result<String, EmitError> {
        let node = &self.program.nodes[id];
        match node.stage {
            Stage::Constant => return self.constant(id, node),
            Stage::Track | Stage::Frame => return Ok(format!("u.{}", self.uniform_of[&id])),
            Stage::Pixel => {}
        }
        Ok(match &node.op {
            Op::Given(Role::Pixel {
                wgsl,
                component,
                width,
                ..
            }) => match width {
                1 => wgsl.to_string(),
                _ => format!("{wgsl}.{}", component_name(*component)),
            },
            Op::Given(Role::LoopState {
                loop_index,
                component,
            }) => format!("l{loop_index}_s{component}"),
            Op::Iterate(loop_index) => {
                let state: Vec<String> = (0..node.width)
                    .map(|c| format!("l{loop_index}_s{c}"))
                    .collect();
                match node.width {
                    1 => state[0].clone(),
                    2..=4 => format!("vec{}<f32>({})", node.width, state.join(", ")),
                    _ => return Err(width_error(id, node)),
                }
            }
            Op::Component(i) => match self.program.nodes[node.children[0]].op {
                Op::Iterate(loop_index) => format!("l{loop_index}_s{i}"),
                _ => format!("n{id}"),
            },
            Op::Tuple if self.reads_state(node) => self.vector(node.width, &node.children)?,
            Op::Tuple if node.width > 4 => return Err(width_error(id, node)),
            _ => format!("n{id}"),
        })
    }

    /// A component of a loop's final state is its state variable, and a tuple of them a
    /// constructor: neither needs a `let`.
    fn reads_state(&self, node: &Node) -> bool {
        let is_state = |c: &NodeId| match self.program.nodes[*c].op {
            Op::Iterate(_) | Op::Given(Role::LoopState { .. }) => true,
            Op::Component(_) => matches!(
                self.program.nodes[self.program.nodes[*c].children[0]].op,
                Op::Iterate(_)
            ),
            _ => false,
        };
        match node.op {
            Op::Component(_) => is_state(&node.children[0]),
            Op::Tuple => node.width <= 4 && node.children.iter().all(is_state),
            _ => false,
        }
    }

    fn constant(&self, id: NodeId, node: &Node) -> Result<String, EmitError> {
        match &node.op {
            Op::Constant(x) => Ok(literal(*x)),
            Op::Tuple => self.vector(node.width, &node.children),
            _ => Err(EmitError::NotPerPixel {
                what: format!("{:?}", node.op),
                node: id,
                span: node.span.clone(),
            }),
        }
    }

    fn vector(&self, width: usize, children: &[NodeId]) -> Result<String, EmitError> {
        let elements: Vec<String> = children
            .iter()
            .map(|&c| self.expr(c))
            .collect::<Result<_, _>>()?;
        Ok(format!("vec{width}<f32>({})", elements.join(", ")))
    }
}

fn width_error(node: NodeId, of: &Node) -> EmitError {
    EmitError::Width {
        width: of.width,
        node,
        span: of.span.clone(),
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
