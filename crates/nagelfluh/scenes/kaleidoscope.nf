// Kaleidoscopic octahedral IFS fractal: 8 fold-and-rotate iterations sculpted into a sharp
// floating crystal star. Bass opens the fold offset, onsets kick the internal rotation, and
// brightness turns the symmetry planes.

use track;

in = given (p: (Num, Num, Num), t: Num);
p = in.p;
t = in.t;

iterations = 8;

bass = clamp ((track.smooth 0.25 track.mel_2 t + 70.0) / 40.0) 0.0 1.0;
kick = clamp (track.envelope 0.01 0.30 track.onset_strength t / 6.0) 0.0 1.0;
bright = clamp (track.smooth 0.35 track.centroid t / 4000.0) 0.0 1.0;

// Global rotation around Y.
gy = 0.20 * t;
cg = cos gy;
sg = sin gy;
p0 = (cg * p.0 - sg * p.2, p.1, sg * p.0 + cg * p.2);

scale = 2.15;
// Offset carves open crystalline arches and sharp spires.
ox = 1.28 + 0.16 * bass;
oy = 0.96 + 0.14 * kick;
oz = 0.42 + 0.16 * bright;

a1 = 0.52 + 0.24 * kick + 0.08 * sin (0.4 * t);
c1 = cos a1;
s1 = sin a1;
a2 = 0.34 + 0.28 * bright + 0.06 * cos (0.3 * t);
c2 = cos a2;
s2 = sin a2;

// Octahedral fold -> sort axes -> rotate -> scale & shift.
step_kifs = (state :: (Num, Num, Num, Num)) =>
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
    // Rotate in xy then yz.
    rx = c1 * x2 - s1 * y2;
    ry0 = s1 * x2 + c1 * y2;
    ry = c2 * ry0 - s2 * z2;
    rz = s2 * ry0 + c2 * z2;
    (rx * scale - ox, ry * scale - oy, rz * scale - oz, state.3 * scale);

s_init = 1.38 - 0.10 * kick;
final = iterate iterations step_kifs (p0 * s_init, 1.0);
zf = (final.0, final.1, final.2);

// Sharp slender octahedron-bar at the final fold so the crystal has deep open cavities.
d_oct = (abs zf.0 + abs zf.1 + abs zf.2 - 0.52) * 0.5773503;
d_bar = length (max (abs zf - (0.55, 0.14, 0.14)) 0.0) - 0.03;
provide 0.70 * min d_oct d_bar / (final.3 * s_init)
