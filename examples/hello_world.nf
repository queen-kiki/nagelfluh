def Fruit :: Type = lift (#banana | #apple | #berry | #watermelon);

def Blendable :: Type = Fruit | #chocolate@1;

def ConstructionMaterial :: Type = #reinforced_concrete@1;

def Ingredient :: Type = Blendable | ConstructionMaterial;

def smoothie_recipes :: Ingredient* =
    (#banana | #apple), (#berry | #chocolate | #reinforced_concrete);

def blender :: Blendable* -> (smoothie: Blendable*) = (recipe :: Blendable*) => smoothie: recipe;
def omni_blender :: Ingredient* -> (smoothie: Ingredient*) = (recipe :: Ingredient*) =>
    smoothie: recipe;

// Each blender takes the recipes it can blend; together they take them all.
def blender_arsenal :: Ingredient* -> (smoothie: Ingredient*) = blender | omni_blender;

// `&` asks: the recipes made of sweet things only.
def Sweet :: Type = lift (#banana | #berry | #chocolate);
def sweet_recipes :: Sweet* = smoothie_recipes & lower (Sweet*);

// A recursive type: a glass with any number of layers in it.
def Layered :: Type = μ L. glass: () | layer: (Blendable, L);
def parfait :: Layered = layer: (#berry, layer: (#chocolate, layer: (#banana, glass: ())));

// `fold` replaces every box, innermost first: an empty glass holds nothing, a layer is its
// ingredient and then what was under it.
def pour :: Layered -> Blendable* = (drink :: Layered) =>
    fold (((g :: (glass: ())) => ()) | ((l :: (layer: Blendable*)) => l.layer)) drink;

// What comes out of each.
def Drinks :: Type = (
    arsenal: (smoothie: Ingredient*),
    sweet: (smoothie: Blendable*),
    poured: (smoothie: Blendable*)
);

def main :: Drinks = (
    arsenal: blender_arsenal smoothie_recipes,
    sweet: blender sweet_recipes,
    poured: blender (pour parfait)
);
