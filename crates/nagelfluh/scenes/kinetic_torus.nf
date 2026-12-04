// Kinetic torus knot: a continuous (5, 3) braided torus knot woven via 5-fold polar symmetry
// around a grooved crystalline core, encircled by a tilted halo ring. Onsets kick the braid
// pulse and core expansion, bass swells the strands, and brightness ripples along the weave.

use track;

in = given (p: (Num, Num, Num), t: Num);
p = in.p;
t = in.t;

bass = clamp ((track.smooth 0.22 track.mel_2 t + 70.0) / 40.0) 0.0 1.0;
kick = clamp (track.envelope 0.01 0.28 track.onset_strength t / 6.0) 0.0 1.0;
level = clamp (track.smooth 0.4 track.rms t / 0.35) 0.0 1.0;
bright = clamp (track.smooth 0.3 track.centroid t / 4000.0) 0.0 1.0;

// Smooth tumbling orientation.
ga1 = 0.26 * t;
cg1 = cos ga1;
sg1 = sin ga1;
px1 = cg1 * p.0 - sg1 * p.2;
pz1 = sg1 * p.0 + cg1 * p.2;

ga2 = 0.52 + 0.16 * sin (0.3 * t);
cg2 = cos ga2;
sg2 = sin ga2;
pz2 = cg2 * pz1 - sg2 * p.1;
py2 = sg2 * pz1 + cg2 * p.1;
p0 = (px1, py2, pz2);

// Cylindrical coordinates around the torus major circle.
major_r = 0.78 + 0.09 * level + 0.06 * kick;
angle = atan2 p0.2 p0.0;
u0 = length (p0.0, p0.2) - major_r;
v0 = p0.1;

// Polar-fold the tube cross-section into 5 sectors; a 0.6 * angle twist (3/5 turn per loop)
// closes seamlessly into a single continuous (5, 3) torus knot.
sector = 1.2566371;
half_sector = 0.6283185;
twist = 0.6 * angle + 0.85 * t + 0.65 * kick;
tube_r = length (u0, v0);
tube_a = atan2 v0 u0 + twist;
folded_a = mod (tube_a + half_sector) sector - half_sector;

orbit_r = 0.17 + 0.06 * kick + 0.04 * bass;
strand_r = 0.048 + 0.024 * bass + 0.012 * bright * sin (5.0 * angle + 3.0 * t);

fx = tube_r * cos folded_a - orbit_r;
fy = tube_r * sin folded_a;
braid = 0.65 * (length (fx, fy) - strand_r);

// Central grooved octahedron-sphere core spinning counter to the braid.
ca = -0.6 * t;
cc = cos ca;
sc = sin ca;
pc = (cc * p0.0 - sc * p0.2, p0.1, sc * p0.0 + cc * p0.2);
ripple = 0.022 * (0.4 + bright) * sin (12.0 * pc.0) * sin (12.0 * pc.1) * sin (12.0 * pc.2);
core_sph = length pc - (0.30 + 0.10 * kick) + ripple;
core_oct = (abs pc.0 + abs pc.1 + abs pc.2) * 0.5773503 - (0.34 + 0.09 * bass);
core = max core_sph (core_oct - 0.035);

// Outer delicate tilted halo ring.
ha = 1.05 + 0.28 * kick;
ch = cos ha;
sh = sin ha;
hy = ch * p0.1 - sh * p0.2;
hz = sh * p0.1 + ch * p0.2;
halo = length (length (p0.0, hz) - (1.16 + 0.07 * kick), hy) - (0.018 + 0.010 * bass);

// Smooth blend between braid and core.
h = clamp (0.5 + 0.5 * (core - braid) / 0.10) 0.0 1.0;
sculpture = mix core braid h - 0.10 * h * (1.0 - h);

provide min sculpture halo
