// Kinetic Menger cathedral: a 5-iteration rotated Menger cross-fractal. Each fold turns
// slightly with the audio, turning the carved sponge into an alien kinetic monolith with deep
// shadowed corridors.

use track;

in = given (p: (Num, Num, Num), t: Num);
p = in.p;
t = in.t;

iterations = 5;

bass = clamp ((track.smooth 0.3 track.mel_2 t + 70.0) / 40.0) 0.0 1.0;
kick = clamp (track.envelope 0.01 0.35 track.onset_strength t / 6.0) 0.0 1.0;
level = clamp (track.smooth 0.45 track.rms t / 0.35) 0.0 1.0;
bright = clamp (track.smooth 0.35 track.centroid t / 4000.0) 0.0 1.0;

// Slow tumble in 3D (flat trig for fast compile).
ga1 = 0.16 * t;
cg1 = cos ga1;
sg1 = sin ga1;
px1 = cg1 * p.0 - sg1 * p.2;
pz1 = sg1 * p.0 + cg1 * p.2;

ga2 = 0.10 * t;
cg2 = cos ga2;
sg2 = sin ga2;
pz2 = cg2 * pz1 - sg2 * p.1;
py2 = sg2 * pz1 + cg2 * p.1;
p0 = (px1, py2, pz2);

fold_rot = 0.045 + 0.11 * kick + 0.04 * sin (0.35 * t);
cf1 = cos fold_rot;
sf1 = sin fold_rot;
fold_tilt = 0.035 + 0.08 * bright;
cf2 = cos fold_tilt;
sf2 = sin fold_tilt;
hole_shift = 0.94 + 0.14 * level;

// Menger fold with per-iteration micro-rotation.
step_menger = (state :: (Num, Num, Num, Num)) =>
    x0 = abs state.0;
    y0 = abs state.1;
    z0 = abs state.2;
    // Sort x >= y >= z.
    x1 = max x0 y0;
    y1 = min x0 y0;
    x2 = max x1 z0;
    z1 = min x1 z0;
    y2 = max y1 z1;
    z2 = min y1 z1;
    // Menger scaling and cross-tunnel fold.
    mx = x2 * 3.0 - 2.0;
    my = y2 * 3.0 - 2.0;
    mz0 = z2 * 3.0;
    mz = mz0 - 2.0 * step 1.0 mz0;
    // Slight twist between levels for kinetic architecture.
    rx = cf1 * mx - sf1 * my;
    ry0 = sf1 * mx + cf1 * my;
    ry = cf2 * ry0 - sf2 * mz;
    rz = sf2 * ry0 + cf2 * mz;
    (rx, ry, rz, state.3 * 3.0);

// Scale so the monolith sits cleanly inside the default camera frame.
final = iterate iterations step_menger (p0 * (1.26 - 0.10 * kick), 1.0);
zf = (final.0, final.1, final.2);

// Rounded box SDF at the final scale.
q = abs zf - (hole_shift, hole_shift, hole_shift);
d_box = length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0 - (0.04 + 0.025 * bass);

// Divide by accumulated scale (1.26 initial scale * final.3) with Lipschitz margin.
d_sponge = 0.72 * d_box / (final.3 * (1.26 - 0.10 * kick));

// Carve a soft spherical sanctuary in the middle when loudness rises.
sanctuary = (0.34 + 0.14 * bass) - length p0;
provide max d_sponge sanctuary
