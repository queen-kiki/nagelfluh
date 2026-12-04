// Gyroid carapace: a hollow, twisted minimal-surface lattice wrapped around a pulsing core and
// encircled by two tilted orbital rings. Bass swells the lattice struts, onsets kick the inner
// core and ring tilt, and loudness expands the outer shell.

use track;

in = given (p: (Num, Num, Num), t: Num);
p = in.p;
t = in.t;

bass = clamp ((track.smooth 0.25 track.mel_2 t + 70.0) / 40.0) 0.0 1.0;
kick = clamp (track.envelope 0.01 0.32 track.onset_strength t / 6.0) 0.0 1.0;
level = clamp (track.smooth 0.4 track.rms t / 0.35) 0.0 1.0;
bright = clamp (track.smooth 0.3 track.centroid t / 4000.0) 0.0 1.0;

// Rotate the whole sculpture slowly around Y (flat trig for instant compile).
ga = 0.22 * t;
cg = cos ga;
sg = sin ga;
p0 = (cg * p.0 - sg * p.2, p.1, sg * p.0 + cg * p.2);

// Subtle twist along Y driven by kick.
tw = (0.35 + 0.55 * kick) * p0.1;
ct = cos tw;
st = sin tw;
pw = (ct * p0.0 - st * p0.2, p0.1, st * p0.0 + ct * p0.2);

// Two-octave gyroid minimal surface.
freq = 5.4 + 1.2 * bass;
q1 = pw * freq + (0.4 * t, 0.25 * t, -0.3 * t);
g1 = dot (sin q1) (cos (q1.1, q1.2, q1.0));
q2 = pw * (freq * 2.0) - (0.3 * t, 0.5 * t, 0.2 * t);
g2 = dot (sin q2) (cos (q2.1, q2.2, q2.0));
gyroid = (abs (g1 + 0.28 * bright * g2) - (0.14 + 0.10 * bass)) / freq;

// Hollow spherical shell carved by the gyroid (0.55 factor keeps sphere tracing artifact-free).
shell_r = 0.88 + 0.12 * level + 0.07 * kick;
shell_thick = 0.072 + 0.028 * bass;
shell = abs (length p0 - shell_r) - shell_thick;
carapace = max shell (gyroid * 0.55);

// Pulsing faceted inner core.
core_r = 0.30 + 0.12 * kick + 0.06 * bass;
core_oct = (abs pw.0 + abs pw.1 + abs pw.2) * 0.5773503 - core_r * 1.15;
core_sph = length pw - core_r;
core = mix core_sph core_oct (0.45 + 0.35 * kick);

// Two tilted thin orbital rings.
a1 = 0.55 + 0.25 * kick;
c1 = cos a1;
s1 = sin a1;
r1_y = c1 * p0.1 - s1 * p0.2;
r1_z = s1 * p0.1 + c1 * p0.2;
ring1 = length (length (p0.0, r1_z) - (1.14 + 0.07 * kick), r1_y) - (0.024 + 0.012 * bass);

a2 = -0.65 - 0.20 * bright;
c2 = cos a2;
s2 = sin a2;
r2_x = c2 * p0.0 - s2 * p0.1;
r2_y = s2 * p0.0 + c2 * p0.1;
ring2 = length (length (r2_x, p0.2) - (1.22 + 0.06 * level), r2_y) - (0.018 + 0.010 * kick);

// Smooth blend between carapace and core (inline once for fast compile).
h = clamp (0.5 + 0.5 * (core - carapace) / 0.08) 0.0 1.0;
body = mix core carapace h - 0.08 * h * (1.0 - h);

provide min body (min ring1 ring2)
