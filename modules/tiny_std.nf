// tiny_std: text, whole numbers and floating point numbers, made and read by functions of the
// host. A test of native modules, in one file. A value is spelled with a name: `int #42`,
// `float #1.5`, `text #hello`.

// Every name, `#hello` or `#42`: what spells a value.
native def Name :: Type;
native def Text :: Type;
native def Int :: Type;
native def Float :: Type;

def Bool :: Type = lift (#true | #false);

// The text of a name.
native def text :: Name -> Text;
// How many characters a text has.
native def length :: Text -> Int;

// The whole number a name spells. A name that spells none is in `Name` but gives nothing: no
// type says which names spell numbers.
native def int :: Name -> Int;
// Whole numbers have 64 bits; a sum, a difference or a product past them wraps around.
native def int_add :: Int -> Int -> Int;
native def int_sub :: Int -> Int -> Int;
native def int_mul :: Int -> Int -> Int;
// Rounded towards zero; a divisor of zero gives zero.
native def int_div :: Int -> Int -> Int;
native def int_less :: Int -> Int -> Bool;

// The floating point number a name spells, `#1.5`, `#inf`; as `int`, nothing for one that
// spells none.
native def float :: Name -> Float;
native def float_add :: Float -> Float -> Float;
native def float_sub :: Float -> Float -> Float;
native def float_mul :: Float -> Float -> Float;
native def float_div :: Float -> Float -> Float;
native def float_less :: Float -> Float -> Bool;

native def to_float :: Int -> Float;
// The greatest whole number not above it, held to 64 bits; `#NaN` gives zero.
native def floor :: Float -> Int;
