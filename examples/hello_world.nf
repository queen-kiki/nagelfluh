Fruit = lift (#banana | #apple | #berry | #watermelon);

Blendable = Fruit | #chocolate@1;

smoothie_recipes = (#banana | #apple), (#berry | #chocolate | #reinforced_concrete);

blender = (recipe :: Blendable*) => smoothie: recipe;
omni_blender = (recipe :: (Blendable | #reinforced_concrete@1)*) => smoothie: recipe;

blender_arsenal = blender | omni_blender;

provide blender_arsenal smoothie_recipes
