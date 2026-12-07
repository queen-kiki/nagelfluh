// Arrays: a buffer of bytes seen through a layout. Buffers come from modules that read them and
// from hosts; `view` makes an array of a buffer and a layout that fits it. A view of an array
// is a new layout on the same buffer, worked out here.

native use data;

// What one element is: a number of `bits` bits, its bytes in `order`.
Kind = lift (#float | #int | #uint);
Order = lift (#little | #big);
Scalar = (kind: Kind, bits: Int, order: Order);

// An element: a scalar, or a boxed record of elements, `{u: f64, v: f64}`, stored side by
// side in the order written. The view of a boxed record is the record of the arrays of its
// fields.
Element = Scalar | {Any};

// Where the elements are: `shape` elements along each dimension, `strides` bytes apart, the
// first `offset` bytes into the buffer.
Layout = (element: Element, shape: Int*, strides: Int*, offset: Int);
Layout1 = (element: Scalar, shape: Int, strides: Int, offset: Int);
Layout2 = (element: Scalar, shape: (Int, Int), strides: (Int, Int), offset: Int);

f32 = (kind: #float, bits: 32, order: #little);
f64 = (kind: #float, bits: 64, order: #little);
i32 = (kind: #int, bits: 32, order: #little);
i64 = (kind: #int, bits: 64, order: #little);
u8 = (kind: #uint, bits: 8, order: #little);

// The type of buffers, and of arrays of any layout, of one dimension and of two.
Buffer = data.Buffer;
Arrays = data.view Buffer Layout;
Arrays1 = data.view Buffer Layout1;
Arrays2 = data.view Buffer Layout2;

// The type of the arrays of the layout `l`.
Array = (l :: Layout) => data.view Buffer (lift l);

// The array of `buffer` through `layout`, when the layout fits the buffer.
view = data.view;
// What an array is made of: `array: (buffer: .., layout: ..)`.
open = data.open;
// The element at an index, one number per dimension.
get = data.get;
// Every element, the last dimension fastest.
values = data.values;

// The views below compute byte offsets with the numbers of the language, which are f32: exact
// up to 16 MiB into a buffer.
layout_of = (a :: Arrays) => (open a).array.layout;
buffer_of = (a :: Arrays) => (open a).array.buffer;

// The array `a` through another layout on its buffer.
relaid = (a :: Arrays) => (l :: Layout) => view (buffer_of a) l;

// Row `i` of a two-dimensional array.
row = (a :: Arrays2) => (i :: Int) =>
    l = layout_of a;
    relaid a (element: l.element, shape: l.shape.1, strides: l.strides.1, offset: l.offset + i * l.strides.0);

// Column `j` of a two-dimensional array.
column = (a :: Arrays2) => (j :: Int) =>
    l = layout_of a;
    relaid a (element: l.element, shape: l.shape.0, strides: l.strides.0, offset: l.offset + j * l.strides.1);

// A two-dimensional array with its dimensions swapped.
transpose = (a :: Arrays2) =>
    l = layout_of a;
    relaid a (element: l.element, shape: (l.shape.1, l.shape.0), strides: (l.strides.1, l.strides.0), offset: l.offset);

// Elements `from` up to `to` of a one-dimensional array.
slice = (a :: Arrays1) => (from :: Int) => (to :: Int) =>
    l = layout_of a;
    relaid a (element: l.element, shape: to - from, strides: l.strides, offset: l.offset + from * l.strides.0);

provide (
    Kind: Kind,
    Order: Order,
    Scalar: Scalar,
    Element: Element,
    Layout: Layout,
    Layout1: Layout1,
    Layout2: Layout2,
    f32: f32,
    f64: f64,
    i32: i32,
    i64: i64,
    u8: u8,
    Buffer: Buffer,
    Arrays: Arrays,
    Arrays1: Arrays1,
    Arrays2: Arrays2,
    Array: Array,
    view: view,
    open: open,
    get: get,
    values: values,
    relaid: relaid,
    row: row,
    column: column,
    transpose: transpose,
    slice: slice
)
