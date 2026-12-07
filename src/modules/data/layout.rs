//! A layout: where the elements of an array are in its buffer. Read from a tuple of the core,
//! `(element: (kind: #float, bits: 64, order: #little), shape: (n, m), strides: (8 * m, 8),
//! offset: 0)`, strides and offset in bytes; numbers on any level, so that a layout that is a
//! type is read the same. Whether a layout fits a buffer, where an element is, and the number
//! there. Knows tuples of the core; nothing of the store or of operations.

use nagelfluh_core::data::{Atom, LabelName, Token};

/// What an element is. Closed: the numbers a buffer holds in v1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Float,
    Int,
    Uint,
}

/// The order of an element's bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    Little,
    Big,
}

/// One element: a number of `bits` bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scalar {
    pub kind: Kind,
    pub bits: u32,
    pub order: Order,
}

/// A layout read from a tuple. Invariant: the scalar is one the module decodes, and shape and
/// strides have one entry per dimension.
#[derive(Clone, Debug, PartialEq)]
pub struct Layout {
    scalar: Scalar,
    shape: Vec<u64>,
    strides: Vec<i64>,
    offset: i64,
}

impl Layout {
    /// The layout `tuple` says, when it is one.
    pub fn read(tuple: &[Atom]) -> Option<Layout> {
        let element = field(tuple, "element")?;
        let scalar = Scalar {
            kind: match name(field(element, "kind")?)? {
                "float" => Kind::Float,
                "int" => Kind::Int,
                "uint" => Kind::Uint,
                _ => return None,
            },
            bits: u32::try_from(whole(field(element, "bits")?)?).ok()?,
            order: match name(field(element, "order")?)? {
                "little" => Order::Little,
                "big" => Order::Big,
                _ => return None,
            },
        };
        let decoded = match scalar.kind {
            Kind::Float => matches!(scalar.bits, 32 | 64),
            Kind::Int | Kind::Uint => matches!(scalar.bits, 8 | 16 | 32 | 64),
        };
        let shape: Option<Vec<u64>> = field(tuple, "shape")?
            .iter()
            .map(|atom| u64::try_from(whole(std::slice::from_ref(atom))?).ok())
            .collect();
        let strides: Option<Vec<i64>> = field(tuple, "strides")?
            .iter()
            .map(|atom| whole(std::slice::from_ref(atom)))
            .collect();
        let (shape, strides) = (shape?, strides?);
        let offset = whole(field(tuple, "offset")?)?;
        (decoded && shape.len() == strides.len()).then_some(Layout {
            scalar,
            shape,
            strides,
            offset,
        })
    }

    pub fn scalar(&self) -> Scalar {
        self.scalar
    }

    /// How many elements the array has.
    pub fn count(&self) -> u64 {
        self.shape.iter().product()
    }

    /// Whether every element lies inside a buffer of `bytes` bytes.
    pub fn fits(&self, bytes: u64) -> bool {
        if self.count() == 0 {
            return self.offset >= 0;
        }
        let reach = |(stride, size): (&i64, &u64)| i128::from(*stride) * i128::from(*size - 1);
        let reaches = self.strides.iter().zip(&self.shape).map(reach);
        let (low, high) = reaches.fold((0, 0), |(low, high), step| {
            (low + step.min(0), high + step.max(0))
        });
        let first = i128::from(self.offset) + low;
        let last = i128::from(self.offset) + high + i128::from(self.scalar.bits / 8);
        first >= 0 && last <= i128::from(bytes)
    }

    /// Where the element at `index` starts, when `index` is in the shape.
    pub fn position(&self, index: &[u64]) -> Option<usize> {
        let inside = index.len() == self.shape.len()
            && index.iter().zip(&self.shape).all(|(i, size)| i < size);
        if !inside {
            return None;
        }
        let steps = index.iter().zip(&self.strides);
        let step = |(i, stride): (&u64, &i64)| i128::from(*i) * i128::from(*stride);
        let at = i128::from(self.offset) + steps.map(step).sum::<i128>();
        usize::try_from(at).ok()
    }

    /// Every index of the shape, the last dimension fastest.
    pub fn indices(&self) -> Vec<Vec<u64>> {
        let mut all = vec![Vec::new()];
        for size in &self.shape {
            all = all
                .into_iter()
                .flat_map(|index| (0..*size).map(move |i| [index.as_slice(), &[i]].concat()))
                .collect();
        }
        all
    }
}

impl Scalar {
    /// The number in `bytes`, which holds at least one element.
    pub fn decode(self, bytes: &[u8]) -> Option<f64> {
        let size = (self.bits / 8) as usize;
        let mut raw: Vec<u8> = bytes.get(..size)?.to_vec();
        if self.order == Order::Big {
            raw.reverse();
        }
        let bytes = |raw: &[u8]| -> [u8; 8] {
            let mut wide = [0; 8];
            wide[..raw.len()].copy_from_slice(raw);
            wide
        };
        let unsigned = u64::from_le_bytes(bytes(&raw));
        let sign_bit = 1_u64 << (self.bits - 1);
        Some(match (self.kind, self.bits) {
            (Kind::Float, 32) => f64::from(f32::from_bits(unsigned as u32)),
            (Kind::Float, _) => f64::from_bits(unsigned),
            (Kind::Uint, _) => unsigned as f64,
            (Kind::Int, 64) => unsigned as i64 as f64,
            (Kind::Int, _) if unsigned & sign_bit != 0 => {
                (unsigned as i64 - (1_i64 << self.bits)) as f64
            }
            (Kind::Int, _) => unsigned as f64,
        })
    }
}

/// What the box labelled `label` in `tuple` holds.
pub fn field<'t>(tuple: &'t [Atom], label: &str) -> Option<&'t [Atom]> {
    tuple.iter().find_map(|atom| match atom {
        Atom::Box(Some(LabelName::Written(written)), content) if &**written == label => {
            Some(&**content)
        }
        _ => None,
    })
}

/// The name of a tuple that is one name, on any level.
fn name(tuple: &[Atom]) -> Option<&str> {
    match tuple {
        [Atom::Leaf(leaf)] => match &leaf.token {
            Token::Name(name) => Some(name),
            _ => None,
        },
        _ => None,
    }
}

/// The whole number of a tuple that is one, on any level.
pub fn whole(tuple: &[Atom]) -> Option<i64> {
    match tuple {
        [Atom::Leaf(leaf)] => match leaf.token {
            Token::Number(bits) => {
                let number = f64::from_bits(bits);
                (number.fract() == 0.0).then_some(number as i64)
            }
            _ => None,
        },
        _ => None,
    }
}
