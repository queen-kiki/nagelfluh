// A scene that shows what a view of a program must show: a record read by label, a sum, an
// overloaded function with one alternative taking its argument, a feed with a warning and one
// with an error.

use math;
use sdf;
use std;

p = given std.math.Vec3;
t = given Num;

shape = (size: 0.4, speed: 2.0);
grow = ((x :: Num) => 1.0 + 0.2 * math.sin x) | ((x :: std.math.Vec2) => x.0 + x.1);
pulse = grow (t * shape.speed);
either = (a: 0.1) | 0.2;
loose = math.clamp either.a 0.0 1.0;
wrong = math.clamp shape.weight 0.0 1.0;
ball = sdf.sphere p (shape.size * pulse);
provide math.min ball (sdf.box p (loose, loose, wrong))
