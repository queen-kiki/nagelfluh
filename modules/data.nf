// Arrays: a buffer of bytes seen through a layout. Buffers come from modules that read them and
// from hosts; `view` makes an array of a buffer and a layout that fits it. A view of an array
// is a new layout on the same buffer, worked out here.

#![no_std]

private native mod data;
private mod prelude;
use prelude.*;

// A size: a count, a stride or an offset in bytes, a whole number. Sizes are computed exactly
// with `size`, not with the arithmetic of the language, which is f32.
def Size :: Type = Int;
def size :: (add: Size -> Size -> Size, sub: Size -> Size -> Size, mul: Size -> Size -> Size) =
    (add: data.size_add, sub: data.size_sub, mul: data.size_mul);

// What one element is: a number of `bits` bits, its bytes in `order`.
def Kind :: Type = lift (#float | #int | #uint);
def Order :: Type = lift (#little | #big);
def Scalar :: Type = (kind: Kind, bits: Size, order: Order);

// An element: a scalar, or a boxed record of elements, `{u: f64, v: f64}`, stored side by
// side in the order written. The view of a boxed record is the record of the arrays of its
// fields.
def Element :: Any = Scalar | {Any};

// Where the elements are: `shape` elements along each dimension, `strides` bytes apart, the
// first `offset` bytes into the buffer.
def Layout :: Any = (element: Element, shape: Size*, strides: Size*, offset: Size);
def Layout1 :: Type = (element: Scalar, shape: Size, strides: Size, offset: Size);
def Layout2 :: Type = (element: Scalar, shape: (Size, Size), strides: (Size, Size), offset: Size);

def f32 :: Scalar = (kind: #float, bits: 32, order: #little);
def f64 :: Scalar = (kind: #float, bits: 64, order: #little);
def i32 :: Scalar = (kind: #int, bits: 32, order: #little);
def i64 :: Scalar = (kind: #int, bits: 64, order: #little);
def u8 :: Scalar = (kind: #uint, bits: 8, order: #little);

// The type of buffers, and of arrays of any layout, of one dimension and of two.
def Buffer :: Type = data.Buffer;
def Arrays :: Any = data.view Buffer Layout;
def Arrays1 :: Any = data.view Buffer Layout1;
def Arrays2 :: Any = data.view Buffer Layout2;

// The type of the arrays of the layout `l`.
def Array :: Layout -> Any = (l :: Layout) => data.view Buffer (lift l);

// The array of `buffer` through `layout`, when the layout fits the buffer.
def view :: Buffer -> Layout -> Any = data.view;
// What an array is made of: `array: (buffer: .., layout: ..)`.
def open :: Arrays -> Any = data.open;
// The element at an index, one number per dimension.
def get :: Arrays -> Size* -> Any = data.get;
// Every element, the last dimension fastest.
def values :: Arrays -> Any = data.values;

def layout_of :: Arrays -> Layout = (a :: Arrays) => (open a).array.layout;
def buffer_of :: Arrays -> Buffer = (a :: Arrays) => (open a).array.buffer;

// The array `a` through another layout on its buffer.
def relaid :: Arrays -> Layout -> Any = (a :: Arrays) => (l :: Layout) => view (buffer_of a) l;

// Row `i` of a two-dimensional array.
def row :: Arrays2 -> Size -> Any = (a :: Arrays2) => (i :: Size) =>
    let l = layout_of a;
    relaid a (element: l.element, shape: l.shape.1, strides: l.strides.1, offset: size.add l.offset (size.mul i l.strides.0));

// Column `j` of a two-dimensional array.
def column :: Arrays2 -> Size -> Any = (a :: Arrays2) => (j :: Size) =>
    let l = layout_of a;
    relaid a (element: l.element, shape: l.shape.0, strides: l.strides.0, offset: size.add l.offset (size.mul j l.strides.1));

// A two-dimensional array with its dimensions swapped.
def transpose :: Arrays2 -> Any = (a :: Arrays2) =>
    let l = layout_of a;
    relaid a (element: l.element, shape: (l.shape.1, l.shape.0), strides: (l.strides.1, l.strides.0), offset: l.offset);

// Elements `from` up to `to` of a one-dimensional array.
def slice :: Arrays1 -> Size -> Size -> Any = (a :: Arrays1) => (from :: Size) => (to :: Size) =>
    let l = layout_of a;
    relaid a (element: l.element, shape: size.sub to from, strides: l.strides, offset: size.add l.offset (size.mul from l.strides));
