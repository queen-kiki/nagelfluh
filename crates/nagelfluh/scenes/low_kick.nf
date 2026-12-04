// A box kicked by onsets of the low band, analysed here from the track itself: band pass 40 to
// 120 Hz, its mel spectrum, its onset strength, onsets picked on it, triggered as pulses and
// followed by an envelope. Satellites drift out with the loudness of the whole track.

low = mel 64.0 80.0 (stft 2048.0 512.0 (band_pass 40.0 120.0 audio));
onsets = onset_pick 2.0 0.1 50.0 0.07 (onset_strength_curve 3.0 low) (band_maximum low);
kick = clamp (read (envelope_curve 0.005 0.3 (trigger 200.0 0.0 onsets)) t) 0.0 1.0;
level = clamp (read (rms_curve 2048.0 512.0 audio) t / 0.4) 0.0 1.0;

size = knob 0.3 (min: 0.1, max: 0.6) + knob 0.25 (min: 0.0, max: 0.6, label: "kick size") * kick;
q = abs p - (size, size, size);
box = length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0 - 0.03;
satellites = length (abs p - (0.7, 0.7, 0.7) * (1.0 + 0.3 * level)) - 0.08;
min box satellites
