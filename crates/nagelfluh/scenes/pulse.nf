// A sphere whose radius follows the smoothed loudness.

in = given (p: (Num, Num, Num), t: Num);
radius = 1.0 + 0.2 * smooth 0.1 rms in.t;
provide length in.p - radius
