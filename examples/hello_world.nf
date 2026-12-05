Fruit = lift (#banana | #apple | #berry | # chocolate);

smoothie_recipes = (#banana | #apple), (#berry | #chocolate);


blend = recipe => {smoothie: recipe};

provide blend Fruit
