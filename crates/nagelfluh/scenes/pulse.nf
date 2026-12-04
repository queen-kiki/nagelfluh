// A sphere whose radius follows the smoothed loudness.

use track;

open given (p: (Num, Num, Num), t: Num);
radius = 1.0 + 0.2 * track.smooth 0.1 track.rms t;
provide length p - radius
