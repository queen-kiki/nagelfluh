// Math functions, geometry types and constants, built on native intrinsics.

native use math;

// Two, three and four numbers.
Vec2 = (Num, Num);
Vec3 = (Num, Num, Num);
Vec4 = (Num, Num, Num, Num);

// Half a turn and a whole turn, in radians.
pi = 3.14159265358979;
tau = 6.28318530717959;

// Smaller of `a` and `b`.
min = math.min;
// Larger of `a` and `b`.
max = math.max;
// Absolute value of `x`.
abs = math.abs;
// Sign of `x` (-1, 0 or 1).
sign = math.sign;

// Sine of `x` in radians.
sin = math.sin;
// Cosine of `x` in radians.
cos = math.cos;
// Tangent of `x` in radians.
tan = math.tan;
// Arc sine of `x`.
asin = math.asin;
// Arc cosine of `x`.
acos = math.acos;
// Arc tangent of `x`.
atan = math.atan;
// Angle of `(x, y)` in radians (`atan2 y x`).
atan2 = math.atan2;

// Square root of `x`.
sqrt = math.sqrt;
// `a` raised to the power `b`.
pow = math.pow;
// Natural exponential of `x`.
exp = math.exp;
// Natural logarithm of `x`.
log = math.log;

// Largest whole number at most `x`.
floor = math.floor;
// Fractional part of `x`.
fract = x => x - math.floor x;
// Floored modulo of `a` by `b`.
mod = a => b => a - b * math.floor (a / b);
// Non-negative whole count at most `x`.
count = math.count;

// 1 where `x >= edge`, else 0.
step = math.step;
// `x` clamped between `lo` and `hi`.
clamp = x => lo => hi => math.min (math.max x lo) hi;
// Linear interpolation from `a` to `b` by `s`.
mix = a => b => s => a + (b - a) * s;
// Smooth Hermite interpolation between `edge0` and `edge1`.
smoothstep = edge0 => edge1 => x =>
    s = clamp ((x - edge0) / (edge1 - edge0)) 0 1;
    s * s * (3 - 2 * s);

// Euclidean length of a vector.
length = math.length;
// Dot product of two vectors.
dot = math.dot;
// Unit vector in the direction of `v`.
normalize = v => v / math.length v;

// The numbers larger than `x`, as data: `(x :: Num) -> above x` is the type of the functions
// that give more than they are given.
above = math.above;
// The numbers smaller than `x`.
below = math.below;

provide (
    Vec2: Vec2,
    Vec3: Vec3,
    Vec4: Vec4,
    pi: pi,
    tau: tau,
    min: min,
    max: max,
    abs: abs,
    sign: sign,
    sin: sin,
    cos: cos,
    tan: tan,
    asin: asin,
    acos: acos,
    atan: atan,
    atan2: atan2,
    sqrt: sqrt,
    pow: pow,
    exp: exp,
    log: log,
    floor: floor,
    fract: fract,
    mod: mod,
    count: count,
    step: step,
    clamp: clamp,
    mix: mix,
    smoothstep: smoothstep,
    length: length,
    dot: dot,
    normalize: normalize,
    above: above,
    below: below
)
