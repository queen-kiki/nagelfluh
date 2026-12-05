// Mandelbulb distance estimate (Hart, Quilez), power 8: z -> z^8 + p in spherical
// coordinates with the running derivative dr, six steps, the state kept once past the
// bailout. First built in the node editor alone, then written out by hand to read well.

use math;
use render;

camera = given render.Camera;

power = 8.0;
bailout = 2.0;
steps = 2;

// The distance from p to the bulb.
bulb = p =>
    // One step on the state (z, dr). Past the bailout the state is kept as it is.
    step_bulb = state =>
        z = state.z;
        dr = state.dr;
        r = math.length z;
        theta = math.acos (z.2 / r) * power;
        phi = math.atan2 z.1 z.0 * power;
        next_z = math.pow r power * (math.sin theta * math.cos phi, math.sin phi * math.sin theta, math.cos theta) + p;
        next_dr = math.pow r (power - 1.0) * power * dr + 1.0;
        escaped = math.step bailout r;
        (z: math.mix next_z z escaped, dr: math.mix next_dr dr escaped);
    final = iterate steps step_bulb (z: p, dr: 1.0);
    r = math.length final.z;
    0.5 * math.log r * r / final.dr;

provide render.march bulb (camera: camera, samples: 1)
