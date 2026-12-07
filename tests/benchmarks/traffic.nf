// A small traffic light and tagged-command benchmark.
// Exercises: the standard prelude's `Type`, givens, records, label lookup, projection, named
// tags, sums of functions (domain dispatch), higher-order arrow types, a dependent arrow type,
// ascription, lift, Atom@1*, a function of a pair, a generic fold over a chain and local
// definitions.

def Light :: Type = lift (#red | #green | #amber);
def Cars :: Type = lift (#few | #many);
def Reason :: Type = lift (#walk | #rain);
def State :: Any = (light: Light, queue: Any);

// Tagged commands: #go turns the light green, #stop turns it amber and queues the reason,
// #wait leaves it as it is.
def Command :: Type = (kind: lift #go) | (kind: lift #stop, reason: Reason) | (kind: lift #wait);
def apply_cmd :: Command -> State -> State =
    ((cmd :: (kind: lift #go)) => (s :: State) =>
      (light: #green, queue: s.queue))
  | ((cmd :: (kind: lift #stop, reason: Reason)) => (s :: State) =>
      (light: #amber, queue: (s.queue, cmd.reason)))
  | ((cmd :: (kind: lift #wait)) => (s :: State) =>
      s);

// A transformation of a pair.
def swap_pair :: (Cars, Light) -> (Light, Cars) = (p :: (Cars, Light)) => (p.1, p.0);

// The light after a light, and a higher-order combinator with an arrow type and ascription.
def next :: Light -> Light =
    ((l :: lift #red) => #green) | ((l :: lift #green) => #amber) | ((l :: lift #amber) => #red);
def apply_twice :: (Light -> Light) -> Light -> Light =
    (f :: Light -> Light) => (x :: Light) => f (f x);
def later :: Light = (apply_twice next #red) :: Light;

// Level-polymorphic identity via Atom@1*, lift, and unbox.
def id0 :: Atom@1* -> Atom@1* = (x :: Atom@1*) => x;
def checked_tag :: Any = unbox {id0 #ok};
def lifted_ok :: Any = lift checked_tag;

// Iteration defined in the language: a fold over a chain of boxes, such as `s: (z: ())`. It steps
// states: a function fits `State -> State` only when it takes all of `State`. A type written
// `(S :: Any) -> ...` for every `S` does not check yet.
def iter :: NatTree -> (State -> State) -> State -> State =
    (n :: NatTree) => (f :: State -> State) => (z :: State) =>
    fold (((k :: (z: ())) => z) | ((k :: (s: State)) => f k.s)) n;

// The light goes round once; what is queued stays.
def step :: State -> State = (s :: State) =>
    let turned = next s.light;
    (light: turned, queue: s.queue);

// The rest of the file is a function of the light and how many cars wait.
given in :: (light: Light, cars: Cars);

def swapped :: (Light, Cars) = swap_pair (in.cars, in.light);
def start :: State = (light: swapped.0, queue: swapped.1);
def after_go :: State = apply_cmd (kind: #go) start;
def after_stop :: State = apply_cmd (kind: #stop, reason: #walk) after_go;
def after_wait :: State = apply_cmd (kind: #wait) after_stop;
// The light goes round four times.
def final :: State = iter (s: (s: (s: (s: (z: ()))))) step after_wait;

def main :: Any =
    (light: final.light, queue: final.queue, later: later, tag: checked_tag, lifted: lifted_ok);
