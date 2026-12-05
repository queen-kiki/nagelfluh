// Signed distance functions, smooth blending, and 3D transforms.

use std;

Vec2 = std.math.Vec2;
Vec3 = std.math.Vec3;

// Distance to a sphere of radius `r` centred at the origin.
sphere = (pos :: Vec3) => (r :: Num) => std.math.length pos - r;

// Distance to an axis-aligned box with half-extents `size`.
box = (pos :: Vec3) => (size :: Vec3) =>
    q = std.math.abs pos - size;
    std.math.length (std.math.max q 0.0) + std.math.min (std.math.max q.0 (std.math.max q.1 q.2)) 0.0;

// Distance to a torus in the XZ plane with radii `(major, minor)`.
torus = (pos :: Vec3) => (radii :: Vec2) =>
    q = (std.math.length (pos.0, pos.2) - radii.0, pos.1);
    std.math.length q - radii.1;

// Polynomial smooth minimum of `a` and `b` with blend radius `k`.
smin = (a :: Num) => (b :: Num) => (k :: Num) =>
    h = std.math.clamp (0.5 + 0.5 * (b - a) / k) 0.0 1.0;
    std.math.mix b a h - k * h * (1.0 - h);

// A point rotated around the X axis by `angle` radians.
rot_x = (angle :: Num) => (pos :: Vec3) =>
    c = std.math.cos angle;
    s = std.math.sin angle;
    (pos.0, c * pos.1 - s * pos.2, s * pos.1 + c * pos.2);

// A point rotated around the Y axis by `angle` radians.
rot_y = (angle :: Num) => (pos :: Vec3) =>
    c = std.math.cos angle;
    s = std.math.sin angle;
    (c * pos.0 - s * pos.2, pos.1, s * pos.0 + c * pos.2);

// A point rotated around the Z axis by `angle` radians.
rot_z = (angle :: Num) => (pos :: Vec3) =>
    c = std.math.cos angle;
    s = std.math.sin angle;
    (c * pos.0 - s * pos.1, s * pos.0 + c * pos.1, pos.2);

// Space mirrored across all three axes.
fold_abs = (pos :: Vec3) => std.math.abs pos;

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
