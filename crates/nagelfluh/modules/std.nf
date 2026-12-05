// The standard library: its parts by name.

use math;

// Whether `e` is of type `t`: `#true` or `#false` for each alternative of `e`.
of_type = e => t => within (lift e) t;

provide (math: math, of_type: of_type)
