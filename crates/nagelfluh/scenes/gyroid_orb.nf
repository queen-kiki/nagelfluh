// Gyroid carapace: a hollow, twisted minimal-surface lattice wrapped around a pulsing core and
// encircled by two tilted orbital rings. Bass swells the lattice struts, onsets kick the inner
// core and ring tilt, and loudness expands the outer shell.

use sdf;
use track;

in = given (p: (Num, Num, Num), t: Num);
p = in.p;
t = in.t;

bass = clamp ((track.smooth 0.25 track.mel_2 t + 70.0) / 40.0) 0.0 1.0;
kick = clamp (track.envelope 0.01 0.32 track.onset_strength t / 6.0) 0.0 1.0;
level = clamp (track.smooth 0.4 track.rms t / 0.35) 0.0 1.0;
bright = clamp (track.smooth 0.3 track.centroid t / 4000.0) 0.0 1.0;

// Rotate the whole sculpture slowly around Y.
ga = 0.22 * t;
p0 = sdf.rot_y ga p;

// Subtle twist along Y driven by kick.
tw = (0.35 + 0.55 * kick) * p0.1;
pw = sdf.rot_y tw p0;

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
shell = abs (sdf.sphere p0 shell_r) - shell_thick;
carapace = max shell (gyroid * 0.55);

// Pulsing faceted inner core.
core_r = 0.30 + 0.12 * kick + 0.06 * bass;
core_oct = (abs pw.0 + abs pw.1 + abs pw.2) * 0.5773503 - core_r * 1.15;
core_sph = sdf.sphere pw core_r;
core = mix core_sph core_oct (0.45 + 0.35 * kick);

// Two tilted thin orbital rings.
a1 = 0.55 + 0.25 * kick;
ring1 = sdf.torus (sdf.rot_x a1 p0) (1.14 + 0.07 * kick, 0.024 + 0.012 * bass);

a2 = -0.65 - 0.20 * bright;
ring2 = sdf.torus (sdf.rot_z a2 p0) (1.22 + 0.06 * level, 0.018 + 0.010 * kick);

// Smooth blend between carapace and core.
body = sdf.smin carapace core 0.08;

provide min body (min ring1 ring2)
