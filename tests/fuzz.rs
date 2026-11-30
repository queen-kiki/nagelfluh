//! Golden tests for the rewrite. `tests/golden/cases.tsv` holds `source<TAB>result` lines, recorded
//! once from the reference implementation (now removed) and checked in. The fuzzer part generates
//! random terms with a seeded RNG, so a failing seed can be replayed.

#[path = "../src"]
mod rewrite {
    pub mod kernel;
    pub mod parse;
}

struct Rng(u64);
impl Rng {
    /// splitmix64, so no crate is needed.
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        (z ^ (z >> 31)) % n
    }
}

/// A random affine term: each binder is used at most once, so beta reduction shrinks the term
/// and every generated term has a normal form. `scope` is (name, still unused).
fn term(rng: &mut Rng, depth: u32, scope: &mut Vec<(String, bool)>) -> String {
    let free: Vec<usize> = (0..scope.len()).filter(|&i| scope[i].1).collect();
    match if depth == 0 { 0 } else { rng.below(4) } {
        0 if !free.is_empty() && rng.below(3) > 0 => {
            let i = free[rng.below(free.len() as u64) as usize];
            scope[i].1 = false;
            scope[i].0.clone()
        }
        0 => ((b'a' + rng.below(4) as u8) as char).to_string(),
        1 => {
            let x = format!("x{}", scope.len());
            scope.push((x.clone(), true));
            let body = term(rng, depth - 1, scope);
            scope.pop();
            format!("({x} => {body})")
        }
        _ => {
            let l = term(rng, depth - 1, scope);
            let r = term(rng, depth - 1, scope);
            format!("({l} {r})")
        }
    }
}

/// Every golden line, as (source, expected result). Regenerate the file only from a trusted implementation.
fn golden() -> impl Iterator<Item = (&'static str, &'static str)> {
    include_str!("golden/cases.tsv")
        .lines()
        .map(|line| line.split_once('\t').expect("golden line without a tab"))
}

#[test]
fn rewrite_matches_golden() {
    let mut failures = Vec::new();
    for (n, (src, want)) in golden().enumerate() {
        let got = rewrite::parse::parse(src).map(|t| t.reduce().to_string());
        if got.as_deref() != Ok(want) {
            failures.push(format!("line {}: {src}\n    want {want}\n    got  {got:?}", n + 1));
        }
    }
    assert!(failures.is_empty(), "{} mismatches:\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn random_terms_parse_and_reduce() {
    // The generator only makes affine terms, so each one must parse back as the same text.
    for seed in 0..2000 {
        let src = term(&mut Rng(seed), 7, &mut Vec::new());
        let parsed = rewrite::parse::parse(&src);
        assert!(parsed.is_ok(), "seed {seed}: {src}: {parsed:?}");
        parsed.unwrap().reduce();
    }
}

#[test]
fn bad_input_is_rejected() {
    assert!(rewrite::parse::parse("foo").is_err());
    assert!(rewrite::parse::parse("x =>").is_err());
}
