// A sphere whose radius follows the smoothed loudness.

use track;

in = given (p: (Num, Num, Num), t: Num);
radius = 1.0 + 0.2 * track.smooth 0.1 track.rms in.t;
provide length in.p - radius
