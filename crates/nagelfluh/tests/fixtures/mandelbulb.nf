// Mandelbulb distance estimate (Hart, Quilez): z -> z^power + p in spherical coordinates,
// with the running derivative dr. The power breathes with the smoothed bass: mel band 2, in dB,
// mapped from -70..-30 dB to 0..1.

use math;
use track;
use std;

in = given (p: std.math.Vec3, t: Num);

iterations = 2;
bass = math.clamp ((track.smooth 0.3 track.mel_2 in.t + 70.0) / 40.0) 0.0 1.0;
power = 6.0;
bailout = 4.0;

// One step on the state: the point z and the running derivative dr. Past the bailout the state
// is kept as it is, in place of a break.
step_bulb = (state :: (z: std.math.Vec3, dr: Num)) =>
    z = state.z;
    dr = state.dr;
    r = math.length z;
    escaped = math.step bailout r;
    radius = math.min r bailout * bass;
    theta = math.acos (math.clamp (z.2 / r) (-1.0) 1.0) * power;
    phi = math.atan2 z.1 z.0 * power;
    next_z = math.pow radius power * (math.sin theta * math.cos phi, math.sin phi * math.sin theta, math.cos theta) + in.p;
    next_dr = math.pow radius (power - 1.0) * power * dr + 1.0;
    (z: math.mix next_z z escaped, dr: math.mix next_dr dr escaped);

final = iterate iterations step_bulb (z: in.p, dr: 1.0);
r = math.length final.z;
provide 0.5 * math.log r * r / final.dr
