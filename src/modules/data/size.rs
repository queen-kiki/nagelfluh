//! Arithmetic on sizes: the whole numbers of layouts, counts and byte offsets, computed exactly
//! in i64, not in f32 as the arithmetic of the language is. The core holds a whole number
//! exactly up to 2^53. Of sizes that are few it computes each combination and refuses one that
//! is not whole or overflows; of more, such as a type, any whole number. Knows the core's data.

use nagelfluh_core::{
    data::{Atom, Data, DataError, Kind, Leaf, Level, Token},
    program::Operation,
};

use super::MAX_EXACT;

/// What an operation on sizes computes. Closed: what layout arithmetic needs.
#[derive(Clone, Copy, Debug)]
pub enum SizeOperation {
    Add,
    Sub,
    Mul,
}

impl SizeOperation {
    fn computed(self, a: i64, b: i64) -> Option<i64> {
        match self {
            SizeOperation::Add => a.checked_add(b),
            SizeOperation::Sub => a.checked_sub(b),
            SizeOperation::Mul => a.checked_mul(b),
        }
    }
}

impl Operation for SizeOperation {
    fn name(&self) -> &str {
        match self {
            SizeOperation::Add => "size_add",
            SizeOperation::Sub => "size_sub",
            SizeOperation::Mul => "size_mul",
        }
    }

    fn apply(&self, arguments: &[Data]) -> Result<Data, DataError> {
        let Some(pairs) = pairs(arguments)? else {
            return Ok(Data::kinds(&[Kind::Whole], 0));
        };
        let results = pairs.into_iter().filter_map(|((a, level), (b, _))| {
            let result = self.computed(a, b)?;
            Some(Data::leaf(&Leaf::new(Token::number(result as f64), level)))
        });
        Ok(results.fold(Data::nothing(), |all, result| all.sum(&result)))
    }

    fn takes_all(&self, arguments: &[Data]) -> Result<bool, DataError> {
        let (first, second) = (&arguments[0], &arguments[1]);
        let (Some(firsts), Some(seconds)) = (first.tuples(MAX_EXACT)?, second.tuples(MAX_EXACT)?)
        else {
            return Ok(true);
        };
        let wholes = |tuples: &[Vec<Atom>]| tuples.iter().all(|tuple| whole(tuple).is_some());
        if !wholes(&firsts) || !wholes(&seconds) {
            return Ok(false);
        }
        let pairs = pairs(arguments)?.unwrap_or_default();
        Ok(pairs
            .into_iter()
            .all(|((a, _), (b, _))| self.computed(a, b).is_some()))
    }
}

type Size = (i64, Level);

/// Every pair of the sizes of the two arguments, when both are few.
fn pairs(arguments: &[Data]) -> Result<Option<Vec<(Size, Size)>>, DataError> {
    let (first, second) = (&arguments[0], &arguments[1]);
    let (Some(firsts), Some(seconds)) = (first.tuples(MAX_EXACT)?, second.tuples(MAX_EXACT)?)
    else {
        return Ok(None);
    };
    let firsts: Vec<Size> = firsts.iter().filter_map(|tuple| whole(tuple)).collect();
    let seconds: Vec<Size> = seconds.iter().filter_map(|tuple| whole(tuple)).collect();
    let pairs = firsts
        .iter()
        .flat_map(|a| seconds.iter().map(move |b| (*a, *b)));
    Ok(Some(pairs.collect()))
}

/// The whole number a tuple of one number is, and its level.
fn whole(tuple: &[Atom]) -> Option<Size> {
    match tuple {
        [Atom::Leaf(leaf)] => match leaf.token {
            Token::Number(bits) => {
                let number = f64::from_bits(bits);
                let in_range = (i64::MIN as f64..i64::MAX as f64).contains(&number);
                (number.fract() == 0.0 && in_range).then_some((number as i64, leaf.level))
            }
            _ => None,
        },
        _ => None,
    }
}
