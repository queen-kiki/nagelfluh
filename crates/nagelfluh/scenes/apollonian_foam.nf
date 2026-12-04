// Apollonian foam: a 7-iteration 3D sphere-inversion gasket bounded inside a floating sphere.
// Bass breathes the inversion radius so nested bubbles swell and divide; onsets pulse the
// overall scale; brightness drifts the fold symmetry.

use track;

in = given (p: (Num, Num, Num), t: Num);
p = in.p;
t = in.t;

iterations = 7;

bass = clamp ((track.smooth 0.25 track.mel_2 t + 70.0) / 40.0) 0.0 1.0;
kick = clamp (track.envelope 0.01 0.30 track.onset_strength t / 6.0) 0.0 1.0;
bright = clamp (track.smooth 0.35 track.centroid t / 4000.0) 0.0 1.0;

// Gentle 3D rotation.
ga = 0.14 * t;
cg = cos ga;
sg = sin ga;
p0 = (cg * p.0 - sg * p.2, p.1, sg * p.0 + cg * p.2);

// Inversion constant driven by bass and kick.
k_inv = 1.24 + 0.22 * bass + 0.10 * kick;
drift = 0.06 * sin (0.25 * t) + 0.08 * bright;

// One Apollonian fold: tile into [-1, 1]^3, then sphere-invert.
step_apo = (state :: (Num, Num, Num, Num)) =>
    z0 = (state.0, state.1, state.2);
    z1 = mod (z0 + 1.0) 2.0 - 1.0;
    z2 = z1 + (drift, -drift, 0.5 * drift) * 0.12;
    r2 = max (dot z2 z2) 0.08;
    k = k_inv / r2;
    (z2 * k, state.3 * k);

s_init = 0.92 - 0.06 * kick;
final = iterate iterations step_apo (p0 * s_init, 1.0);
zf = (final.0, final.1, final.2);

// Symmetric tubular lattice in the inverted space (no flat equatorial slab).
d_xy = length (zf.0, zf.1) - 0.16;
d_yz = length (zf.1, zf.2) - 0.16;
d_zx = length (zf.2, zf.0) - 0.16;
d_foam = 0.28 * min d_xy (min d_yz d_zx) / (final.3 * s_init);

// Bound cleanly in a floating sphere.
bound = length p0 - (1.06 + 0.08 * kick);
provide max d_foam bound
