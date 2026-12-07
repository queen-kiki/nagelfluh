// A small 1D kinematics and tagged-command benchmark.
// Exercises: modules, givens, records, label lookup, projection, named tags,
// sums of functions (domain dispatch), higher-order arrow types, ascription,
// lift, Atom@1*, a function of a pair, a generic fold over a count and local definitions.

use math;

in = given (pos: Num, vel: Num);

// Tagged commands: #thrust pushes forward, #brake damps velocity, #coast does nothing.
apply_cmd =
    ((cmd :: (kind: lift #thrust, force: Num)) => (s :: (x: Num, v: Num)) =>
      (x: s.x, v: s.v + cmd.force))
  | ((cmd :: (kind: lift #brake, factor: Num)) => (s :: (x: Num, v: Num)) =>
      (x: s.x, v: s.v * cmd.factor))
  | ((cmd :: (kind: lift #coast)) => (s :: (x: Num, v: Num)) =>
      s);

// A transformation of a pair of numbers.
scale_pair = (p :: (Num, Num)) => (p.0 * 2.0, p.1 + 1.0);
scaled = scale_pair (in.pos, in.vel);

// Higher-order combinator with an arrow type and ascription.
apply_twice = (f :: Num -> Num) => (x :: Num) => f (f x);
bump = (x :: Num) => x + 0.5;
offset = (apply_twice bump 1.0) :: Num;

// Level-polymorphic identity via Atom@1*, lift, and unbox.
id0 = (x :: Atom@1*) => x;
checked_tag = unbox {id0 #ok};
lifted_ok = lift checked_tag;

// Iteration defined in the language: a fold over the chain of boxes `nat n`. It is generic in
// the type `S` of what it steps: a function fits `S -> S` only when it takes all of `S`.
iter = (S :: Any) => (n :: Int) => (f :: S -> S) => (z :: S) =>
    fold (((k :: (z: ())) => z) | ((k :: (s: S)) => f k.s)) (nat n);

// Integrate kinematics for 4 steps: x' = x + v, v' = v * 0.5 + 1.0.
State = (x: Num, v: Num);
step = (s :: State) =>
    nx = s.x + s.v;
    nv = s.v * 0.5 + 1.0;
    (x: nx, v: nv);

start = (x: scaled.0 + offset, v: scaled.1);
after_thrust = apply_cmd (kind: #thrust, force: 3.0) start;
after_brake = apply_cmd (kind: #brake, factor: 0.5) after_thrust;
after_coast = apply_cmd (kind: #coast) after_brake;
final = iter State 4 step after_coast;

provide (x: final.x, v: final.v, tag: checked_tag, lifted: lifted_ok)
