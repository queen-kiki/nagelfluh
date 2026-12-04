//! WGSL for the pixel stage: one self-contained function from the pixel inputs to a distance,
//! and the declaration of the struct of uniforms it reads, which the frame stage fills. Every
//! pixel node is one `let`, so a shared node is computed once. How the text is spliced into a
//! shader is the caller's business. Knows the residual program, not the renderer.

use std::{collections::HashMap, fmt::Write};

use crate::{
    builtin::wgsl_of,
    eval::Values,
    residual::{Node, NodeId, Op, Program, Residual, Stage, wgsl_type},
};

const AXES: [&str; 4] = ["x", "y", "z", "w"];

/// A field of the uniform struct, fed by a frame- or track-stage node.
#[derive(Clone, Debug, PartialEq)]
pub struct Uniform {
    pub name: String,
    /// Number of components: 1 is `f32`, 2 to 4 are `vecN<f32>`.
    pub width: usize,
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
            words[start..start + uniform.width].copy_from_slice(&frame[uniform.node]);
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
    let (uniforms, size_bytes) = layout(program);
    let mut emitter = Emitter {
        program,
        uniform_of: uniforms.iter().map(|u| (u.node, u.name.clone())).collect(),
        body: String::new(),
    };
    emitter.block()?;
    let result = emitter.expr(program.result)?;
    let mut parameters = String::new();
    for parameter in &residual.parameters {
        let ty = wgsl_type(parameter.width).unwrap_or("f32");
        let _ = write!(parameters, "{}: {ty}, ", parameter.name);
    }
    let text = format!(
        "{}\nfn {function}({parameters}u: {uniform_struct}) -> f32 {{\n{}    return {result};\n}}\n",
        declaration(uniform_struct, &uniforms),
        emitter.body,
    );
    Ok(Shader {
        text,
        uniforms,
        size_bytes,
    })
}

/// The frame- and track-stage nodes the pixel stage reads, with their offsets, and the buffer
/// size.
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
        let ty = wgsl_type(u.width).unwrap_or("f32");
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
    uniform_of: HashMap<NodeId, String>,
    body: String,
}

impl Emitter<'_> {
    /// The pixel nodes, in order.
    fn block(&mut self) -> Result<(), EmitError> {
        for (id, node) in self.program.nodes.iter().enumerate() {
            if node.stage == Stage::Pixel {
                self.statement(id, node)?;
            }
        }
        Ok(())
    }

    fn statement(&mut self, id: NodeId, node: &Node) -> Result<(), EmitError> {
        let value = match &node.op {
            Op::Input(_) => return Ok(()),
            Op::Tuple => self.vector(id, node)?,
            Op::Primitive(primitive) => {
                let Some(template) = wgsl_of(primitive.as_ref()) else {
                    let what = primitive.name().to_owned();
                    return Err(EmitError::NoWgsl { what, node: id });
                };
                let mut text = template.to_string();
                for (k, &child) in node.children.iter().enumerate() {
                    text = text.replace(&format!("{{{k}}}"), &self.expr(child)?);
                }
                text
            }
            Op::Component(i) => format!("{}.{}", self.expr(node.children[0])?, AXES[*i]),
            Op::Constant(_) => {
                let what = format!("{:?}", node.op);
                return Err(EmitError::NoWgsl { what, node: id });
            }
        };
        let ty = node.wgsl_type().ok_or_else(|| width_error(id, node))?;
        let _ = writeln!(self.body, "    let n{id}: {ty} = {value};");
        Ok(())
    }

    /// How a node is read where it is used.
    fn expr(&self, id: NodeId) -> Result<String, EmitError> {
        let node = &self.program.nodes[id];
        match node.stage {
            Stage::Constant => self.constant(id, node),
            Stage::Track | Stage::Frame => Ok(format!("u.{}", self.uniform_of[&id])),
            Stage::Pixel => Ok(match &node.op {
                Op::Input(input) if input.width == 1 => input.name.to_string(),
                Op::Input(input) => format!("{}.{}", input.name, AXES[input.component]),
                _ => format!("n{id}"),
            }),
        }
    }

    fn constant(&self, id: NodeId, node: &Node) -> Result<String, EmitError> {
        match &node.op {
            Op::Constant(x) => Ok(literal(*x)),
            Op::Tuple => self.vector(id, node),
            _ => Err(EmitError::NoWgsl {
                what: format!("{:?}", node.op),
                node: id,
            }),
        }
    }

    fn vector(&self, id: NodeId, node: &Node) -> Result<String, EmitError> {
        if !(2..=4).contains(&node.width) {
            return Err(width_error(id, node));
        }
        let elements: Vec<String> = node
            .children
            .iter()
            .map(|&c| self.expr(c))
            .collect::<Result<_, _>>()?;
        Ok(format!("vec{}<f32>({})", node.width, elements.join(", ")))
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
