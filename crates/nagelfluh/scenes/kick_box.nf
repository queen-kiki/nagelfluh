// A box with a sphere carved out of it, and eight small spheres around it. Every onset kicks the
// box and the satellites outwards; the loudness opens the carved sphere.

in = given (p: (Num, Num, Num), t: Num);

// Shapes a module will provide.
box = (q :: (Num, Num, Num)) => (size :: (Num, Num, Num)) =>
    d = abs q - size;
    length (max d 0.0) + min (max d.0 (max d.1 d.2)) 0.0;
sphere = (q :: (Num, Num, Num)) => (radius :: Num) => length q - radius;
fold_abs = (q :: (Num, Num, Num)) => abs q;

kick = clamp (envelope 0.01 0.35 onset_strength in.t / 6.0) 0.0 1.0;
level = clamp (smooth 0.5 rms in.t / 0.4) 0.0 1.0;

body = max (box in.p ((0.35, 0.35, 0.35) * (1.0 + 0.4 * kick)) - 0.02) (0.45 + 0.12 * level - length in.p);
corner = fold_abs in.p - (0.6, 0.6, 0.6) * (1.0 + 0.5 * kick);
satellites = sphere corner 0.1;
provide min body satellites
