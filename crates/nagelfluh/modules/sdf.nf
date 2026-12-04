// Signed distance functions, smooth blending, and 3D transforms.

// Distance to a sphere of radius `r` centred at the origin.
sphere = (pos :: (Num, Num, Num)) => (r :: Num) => length pos - r;

// Distance to an axis-aligned box with half-extents `size`.
box = (pos :: (Num, Num, Num)) => (size :: (Num, Num, Num)) =>
    q = abs pos - size;
    length (max q 0.0) + min (max q.0 (max q.1 q.2)) 0.0;

// Distance to a torus in the XZ plane with radii `(major, minor)`.
torus = (pos :: (Num, Num, Num)) => (radii :: (Num, Num)) =>
    q = (length (pos.0, pos.2) - radii.0, pos.1);
    length q - radii.1;

// Polynomial smooth minimum of `a` and `b` with blend radius `k`.
smin = (a :: Num) => (b :: Num) => (k :: Num) =>
    h = clamp (0.5 + 0.5 * (b - a) / k) 0.0 1.0;
    mix b a h - k * h * (1.0 - h);

// A point rotated around the X axis by `angle` radians.
rot_x = (angle :: Num) => (pos :: (Num, Num, Num)) =>
    c = cos angle;
    s = sin angle;
    (pos.0, c * pos.1 - s * pos.2, s * pos.1 + c * pos.2);

// A point rotated around the Y axis by `angle` radians.
rot_y = (angle :: Num) => (pos :: (Num, Num, Num)) =>
    c = cos angle;
    s = sin angle;
    (c * pos.0 - s * pos.2, pos.1, s * pos.0 + c * pos.2);

// A point rotated around the Z axis by `angle` radians.
rot_z = (angle :: Num) => (pos :: (Num, Num, Num)) =>
    c = cos angle;
    s = sin angle;
    (c * pos.0 - s * pos.1, s * pos.0 + c * pos.1, pos.2);

// Space mirrored across all three axes.
fold_abs = (pos :: (Num, Num, Num)) => abs pos;

provide (
    sphere: sphere,
    box: box,
    torus: torus,
    smin: smin,
    rot_x: rot_x,
    rot_y: rot_y,
    rot_z: rot_z,
    fold_abs: fold_abs
)
