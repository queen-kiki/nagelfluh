// Mandelbulb distance estimate (Hart, Quilez), power 8, six steps with a bailout of 2, built in
// the node editor alone: drawn nodes written into holes, names as the editor chose them.

use render;
open given (camera: render.Camera);
function_1 = x => (label_1 = (z: x, dr: 1.0); function_2 = x_1 => (z_2 = x_1.z; dr_2 = x_1.dr; x_2 = x; z_2_0_1 = z_2.0; z_2_1_1 = z_2.1; z_2_2_1 = z_2.2; length_2 = length z_2; tuple_1 = ((mul (sin (mul (acos (div z_2_2_1 length_2)) 8.0)) (cos (mul (atan2 z_2_1_1 z_2_0_1) 8.0))), (mul (sin (mul (atan2 z_2_1_1 z_2_0_1) 8.0)) (sin (mul (acos (div z_2_2_1 length_2)) 8.0))), (cos (mul (acos (div z_2_2_1 length_2)) 8.0))); label_2 = (z: (add (mul (pow length_2 8.0) tuple_1) x_2), dr: (add (mul (mul (pow length_2 7.0) 8.0) dr_2) 1.0)); z_3 = label_2.z; dr_3 = label_2.dr; label_3 = (z: (mix z_3 z_2 (step 2.0 length_2)), dr: (mix dr_3 dr_2 (step 2.0 length_2))); label_3); iterate_1 = iterate 6.0 function_2 label_1; z_1 = iterate_1.z; dr_1 = iterate_1.dr; length_1 = length z_1; (div (mul 0.5 (mul (log length_1) length_1)) dr_1));
provide (render.march function_1 (camera: camera, samples: 8.0))
