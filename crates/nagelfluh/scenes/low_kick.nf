// A box kicked by onsets of the low band, analysed here from the track itself: band pass 40 to
// 120 Hz, its mel spectrum, its onset strength, onsets picked on it, triggered as pulses and
// followed by an envelope. Satellites drift out with the loudness of the whole track.

use audio;
use data;

in = given (p: (Num, Num, Num), t: Num, sound: data.Sound);
p = in.p;
t = in.t;

low = audio.mel 64.0 80.0 (audio.stft 2048.0 512.0 (audio.band_pass 40.0 120.0 in.sound));
onsets = audio.onset_pick 2.0 0.1 50.0 0.07 (audio.onset_strength_curve 3.0 low) (audio.band_maximum low);
kick = clamp (data.read (audio.envelope_curve 0.005 0.3 (audio.trigger 200.0 0.0 onsets)) t) 0.0 1.0;
level = clamp (data.read (audio.rms_curve 2048.0 512.0 in.sound) t / 0.4) 0.0 1.0;

size = knob 0.3 (min: 0.1, max: 0.6) + knob 0.25 (min: 0.0, max: 0.6, label: "kick size") * kick;
q = abs p - (size, size, size);
box = length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0 - 0.03;
satellites = length (abs p - (0.7, 0.7, 0.7) * (1.0 + 0.3 * level)) - 0.08;
provide min box satellites
