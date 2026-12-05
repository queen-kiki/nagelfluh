// A box with a sphere carved out of it, and eight small spheres around it. Every onset kicks the
// box and the satellites outwards; the loudness opens the carved sphere.

use math;
use std;
use sdf;
use track;

p = given std.math.Vec3;
t = given Num;

kick = math.clamp (track.envelope 0.01 0.35 track.onset_strength t / 6.0) 0.0 1.0;
level = math.clamp (track.smooth 0.5 track.rms t / 0.4) 0.0 1.0;

body = math.max (sdf.box p ((0.35, 0.35, 0.35) * (1.0 + 0.4 * kick)) - 0.02) (0.45 + 0.12 * level - math.length p);
corner = sdf.fold_abs p - (0.6, 0.6, 0.6) * (1.0 + 0.5 * kick);
satellites = sdf.sphere corner 0.1;
provide math.min body satellites
