// A sphere whose radius follows the smoothed loudness.

use track;
use std;

open given (p: std.math.Vec3, t: Num);
radius = 1.0 + 0.2 * track.smooth 0.1 track.rms t;
provide length p - radius
