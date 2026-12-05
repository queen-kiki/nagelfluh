// A box kicked by onsets of the low band, analysed here from the track itself: band pass 40 to
// 120 Hz, its mel spectrum, its onset strength, onsets picked on it, triggered as pulses and
// followed by an envelope. Satellites drift out with the loudness of the whole track.

use audio;
use data;
use math;
use sdf;
use std;

p = given std.math.Vec3;
t = given Num;
sound = given data.Sound;
a = audio (audio: sound);

low = a.mel 64.0 80.0 (a.stft 2048.0 512.0 (a.band_pass 40.0 120.0 sound));
onsets = a.onset_pick 2.0 0.1 50.0 0.07 (a.onset_strength_curve 3.0 low) (a.band_maximum low);
kick = math.clamp (data.read (a.envelope_curve 0.005 0.3 (a.trigger 200.0 0.0 onsets)) t) 0.0 1.0;
level = math.clamp (data.read (a.rms_curve 2048.0 512.0 sound) t / 0.4) 0.0 1.0;

size = knob 0.3 (min: 0.1, max: 0.6) + knob 0.25 (min: 0.0, max: 0.6, label: "kick size") * kick;
box = sdf.box p (size, size, size) - 0.03;
satellites = sdf.sphere (sdf.fold_abs p - (0.7, 0.7, 0.7) * (1.0 + 0.3 * level)) 0.08;
provide math.min box satellites
