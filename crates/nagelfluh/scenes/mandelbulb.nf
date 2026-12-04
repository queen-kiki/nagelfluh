// Mandelbulb distance estimate (Hart, Quilez): z -> z^power + p in spherical coordinates,
// with the running derivative dr. The power and the radius follow the smoothed bass: mel band 2,
// in dB, mapped from -70..-30 dB to 0..1.

use track;

in = given (p: (Num, Num, Num), t: Num);

iterations = 8;
bass = clamp ((track.smooth 0.3 track.mel_2 in.t + 70.0) / 40.0) 0.0 1.0;
power = 6.0 + 2.0 * bass;
bailout = 2.0;

// One step on the state: the point z and the running derivative dr. Past the bailout the state
// is kept as it is, in place of a break.
step_bulb = (state :: (z: (Num, Num, Num), dr: Num)) =>
    z = state.z;
    dr = state.dr;
    r = length z;
    escaped = step bailout r;
    radius = min r bailout * bass;
    theta = acos (clamp (z.2 / r) (-1.0) 1.0) * power;
    phi = atan2 z.1 z.0 * power;
    next_z = pow radius power * (sin theta * cos phi, sin phi * sin theta, cos theta) + in.p;
    next_dr = pow radius (power - 1.0) * power * dr + 1.0;
    (z: mix next_z z escaped, dr: mix next_dr dr escaped);

final = iterate iterations step_bulb (z: in.p, dr: 1.0);
r = length final.z;
provide 0.5 * log r * r / final.dr
