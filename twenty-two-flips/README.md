# Twenty-two flips

Lay a triangle on the table and flip it over one of its sides, like turning a page. Flip it again over another side, and so on. Never flip over the same side twice in a row, because that would only undo the last flip.

**There is a list of 22 flips that brings every triangle back to exactly where it began**, whatever its shape. With the sides called a, b, c it is

    a bcabc bcabc a cbacb cbacb

**No shorter list works for every triangle.** For shapes with four or more sides 20 flips are enough. For a pyramid with a triangle as its base that rolls over its edges, whatever its shape, it takes 30.

Some special triangles come home sooner. The smallest numbers that occur are 4, 6, 8 and so on up to 22.

## What was known

Much of the argument. Isola and Piergallini wrote down a list of 22 flips of this kind, and the way to turn flips into walks on a map can be put together from earlier work. We did not find 22, 20 and 30 stated as the smallest numbers. "Related work" in the [paper](twenty-two-flips.pdf) says who did what.

## What is checked

| | |
| --- | --- |
| The lists of 22 and 20 bring every shape home | [Lean](lean/) and [paper](twenty-two-flips.pdf) |
| For the triangle with sides 13, 14 and 15 nothing shorter than 22 works | [Lean](lean/) |
| 20 and 30 are the least; which triangles need fewer | [paper](twenty-two-flips.pdf), in part with an exact computation |

[map_walks.cpp](programs/map_walks.cpp) finds the numbers in a second way, with no triangles in it at all.
