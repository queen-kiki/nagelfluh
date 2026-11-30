//! Random differential test: the rewrite in `src/` must reduce every term to what the reference does.
//! Both sides read the same source text through their own copy of `parse.rs`.

mod reference {
    #[path = "ref.rs"]
    pub mod kernel;
    pub mod parse;
}

#[path = "../src"]
mod rewrite {
    pub mod kernel;
    pub mod parse;
}

/// splitmix64, so a failing seed can be replayed without pulling in a crate.
struct Rng(u64);
impl Rng {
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

#[test]
fn rewrite_agrees_with_reference() {
    for seed in 0..2000 {
        let src = term(&mut Rng(seed), 7, &mut Vec::new());
        let want = reference::parse::parse(&src).unwrap().reduce();
        let got = rewrite::parse::parse(&src).unwrap().reduce();
        assert_eq!(got.to_string(), want.to_string(), "seed {seed}: {src}");
    }
}

#[test]
fn parser_reads_the_surface() {
    let show = |s: &str| reference::parse::parse(s).map(|t| t.to_string());
    assert_eq!(show("x => y => x").unwrap(), "(λ. (λ. 1))");
    assert_eq!(show("f a b").unwrap(), "[[f a] b]");
    assert_eq!(show("(x => x x) a").unwrap(), "[(λ. [0 0]) a]");
    assert!(show("foo").is_err());
    assert!(show("x =>").is_err());
}
