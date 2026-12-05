// A small 1D kinematics & tagged-command benchmark outside viz/speerblick.
// Exercises: modules, givens, records, label lookup, projection, named tags,
// sums of functions (domain dispatch), higher-order arrow types, ascription,
// lift, Atom@1*, side-by-side tuple application, local definitions, and iterate.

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

// Side-by-side pair transformation on a 2-tuple of numbers.
scale_pair = (((a :: Num) => a * 2.0), ((b :: Num) => b + 1.0));
scaled = scale_pair (in.pos, in.vel);

// Higher-order combinator with an arrow type and ascription.
apply_twice = (f :: Num -> Num) => (x :: Num) => f (f x);
bump = (x :: Num) => x + 0.5;
offset = (apply_twice bump 1.0) :: Num;

// Level-polymorphic identity via Atom@1*, lift, and unbox.
id0 = (x :: Atom@1*) => x;
checked_tag = unbox {id0 #ok};
lifted_ok = lift checked_tag;

// Iteration defined in-language via structural fold over Peano boxes (`nat`).
iter = (n :: Int) => f => z =>
    fold (((k :: lift #z) => z) | (((k :: lift #s) => ()), ((x :: Any) => f x))) (nat n);

// Integrate kinematics for 4 steps: x' = x + v, v' = v * 0.5 + 1.0.
step = (s :: (x: Num, v: Num)) =>
    nx = s.x + s.v;
    nv = s.v * 0.5 + 1.0;
    (x: nx, v: nv);

start = (x: scaled.0 + offset, v: scaled.1);
after_thrust = apply_cmd (kind: #thrust, force: 3.0) start;
after_brake = apply_cmd (kind: #brake, factor: 0.5) after_thrust;
after_coast = apply_cmd (kind: #coast) after_brake;
final = iter 4 step after_coast;

provide (x: final.x, v: final.v, tag: checked_tag, lifted: lifted_ok)
