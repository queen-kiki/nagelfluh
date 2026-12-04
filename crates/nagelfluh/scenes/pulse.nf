// A sphere whose radius follows the smoothed loudness.

radius = 1.0 + 0.2 * smooth 0.1 rms t;
length p - radius
