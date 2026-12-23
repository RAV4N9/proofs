# What Lean was told

[Rolling.lean](Rolling.lean) checks the rule that carries the page: a pyramid or a sealed envelope that rolls over paper
sets the same corner down on the same point of the grid, whatever way it came. Lean 4.37.1, no libraries, no `sorry`.

| Name | In words |
|---|---|
| `pyramid_fits` | Tip the pyramid over any edges, as often as you like. Every corner on the paper stands on a point where it belongs, and which corner belongs on the point (x, y) depends only on whether x and y are odd. |
| `pyramid_same_print` | Two ways that end on the same triangle end with the same corners on the same points. |
| `Pyramid.tip_keeps_edge` | A check of the definition: in a tip, the two corners on the edge stay on their points. |
| `envelope_fits` | The same for the envelope, turned over its four sides. Which side is down depends only on the place, too. |
| `cube_comes_back_turned` | A cube rolled once around a point of squared paper is back on its square, but turned. |

What Lean was **not** told: that the cut paper is one flat piece and that its copies cover the plane. That step is in
[proof.md](../proof.md), on paper. The model of a tip (which corner goes up, which comes down) is a definition: read it
in the file and compare it with a paper pyramid. `Pyramid.tip_keeps_edge` checks the pyramid's; those of the envelope and the
cube were compared by hand only. The theorems speak of the names of corners, not of lengths or angles.

Build it with `lake build` in this folder. The last lines print the axioms: only Lean's own (`propext`,
`Classical.choice`, `Quot.sound`), and none for the cube.
