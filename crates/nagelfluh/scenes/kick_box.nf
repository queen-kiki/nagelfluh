// A box with a sphere carved out of it, and eight small spheres around it. Every onset kicks the
// box and the satellites outwards; the loudness opens the carved sphere.

use sdf;
use track;

in = given (p: (Num, Num, Num), t: Num);

kick = clamp (track.envelope 0.01 0.35 track.onset_strength in.t / 6.0) 0.0 1.0;
level = clamp (track.smooth 0.5 track.rms in.t / 0.4) 0.0 1.0;

body = max (sdf.box in.p ((0.35, 0.35, 0.35) * (1.0 + 0.4 * kick)) - 0.02) (-sdf.sphere in.p (0.45 + 0.12 * level));
corner = sdf.fold_abs in.p - (0.6, 0.6, 0.6) * (1.0 + 0.5 * kick);
satellites = sdf.sphere corner 0.1;
provide min body satellites
