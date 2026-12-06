Fruit = lift (#banana | #apple | #berry | #watermelon);

Blendable = Fruit | #chocolate@1;

smoothie_recipes = (#banana | #apple), (#berry | #chocolate | #reinforced_concrete);

blender = (recipe :: Blendable*) => smoothie: recipe;
omni_blender = (recipe :: (Blendable | #reinforced_concrete@1)*) => smoothie: recipe;

// Each blender takes the recipes it can blend; together they take them all.
blender_arsenal = blender | omni_blender;

// `&` asks: the recipes made of sweet things only.
Sweet = lift (#banana | #berry | #chocolate);
sweet_recipes = smoothie_recipes & lower (Sweet*);

// A recursive type: a glass with any number of layers in it.
Layered = μ L. glass: () | layer: (Blendable, L);
parfait = (layer: (#berry, layer: (#chocolate, layer: (#banana, glass: ())))) :: Layered;

// `fold` replaces every box, innermost first: an empty glass holds nothing, a layer is its
// ingredient and then what was under it.
pour = (drink :: Layered) =>
    fold (((g :: (glass: ())) => ()) | ((l :: (layer: Any)) => l.layer)) drink;

provide (
    arsenal: blender_arsenal smoothie_recipes,
    sweet: blender sweet_recipes,
    poured: blender (pour parfait)
)
