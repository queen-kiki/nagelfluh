// Mandelbulb distance estimate (Hart, Quilez): z -> z^power + p in spherical coordinates,
// with the running derivative dr. The power breathes with the smoothed bass: mel band 2, in dB,
// mapped from -70..-30 dB to 0..1.

iterations = 8;
bass = clamp ((smooth 0.3 mel_2 t + 70.0) / 40.0) 0.0 1.0;
power = 6.0 + 4.0 * bass;
bailout = 2.0;

// One step on the state (z.x, z.y, z.z, dr). Past the bailout the state is kept as it is, in
// place of a break.
step_bulb : Num 4 -> Num 4 = state =>
    z = (state.0, state.1, state.2);
    dr = state.3;
    r = length z;
    escaped = step bailout r;
    radius = min r bailout;
    theta = acos (clamp (z.2 / r) (-1.0) 1.0) * power;
    phi = atan2 z.1 z.0 * power;
    next_z = pow radius power * (sin theta * cos phi, sin phi * sin theta, cos theta) + p;
    next_dr = pow radius (power - 1.0) * power * dr + 1.0;
    mix (next_z, next_dr) (z, dr) escaped;

final = iterate iterations step_bulb (p, 1.0);
r = length (final.0, final.1, final.2);
0.5 * log r * r / final.3
