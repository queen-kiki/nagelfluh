// A box with a sphere carved out of it, and eight small spheres around it. Every onset kicks the
// box and the satellites outwards; the loudness opens the carved sphere.

kick = clamp (envelope 0.01 0.35 onset_strength t / 6.0) 0.0 1.0;
level = clamp (smooth 0.5 rms t / 0.4) 0.0 1.0;

box : Num 3 -> Num 1 = size => q = abs p - size; length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0;

body = max (box ((0.35, 0.35, 0.35) * (1.0 + 0.4 * kick)) - 0.02) (0.45 + 0.12 * level - length p);
corner = abs p - (0.6, 0.6, 0.6) * (1.0 + 0.5 * kick);
satellites = length corner - 0.1;
min body satellites
