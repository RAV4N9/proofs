# Twenty-two flips: proofs in Lean

Core Lean 4.37.1 only; there is no Mathlib and nothing to download but Lean itself.

    lake build        # checks every proof, runs the small tests, prints the axioms (a few seconds, about 1 GB)

A proof that Lean accepts still has to say the right thing. So read `Flips/Defs.lean`, then `Flips/Statements.lean`; the rest is proof and can be skipped.

| Theorem | In a sentence |
| --- | --- |
| `home_after_22` | Take any corners in the plane and any three sides a, b, c, each between two corners at different places. After the 22 flips every corner is exactly where it was. |
| `home_after_20` | The same with any four sides and the 20 flips. |
| `recipes_fair` | The two recipes have 22 and 20 flips, and if the sides are different, none undoes the flip before it. |
| `none_shorter` | For the triangle with sides 13, 14 and 15: at least one flip, fewer than 22, none undoing the one before, and the triangle does not lie where it lay. So no shorter recipe works for every triangle. |

The coordinates come from any field (`Lean.Grind.Field`): fractions, and the real numbers too, though core Lean does not have them ready made.

**How `none_shorter` works.** The flips of the triangle are motions with fractions in them. A recipe of fewer than 22 flips that led home must have an even number of flips, or the triangle would lie on its other face. So it splits into two halves of equal length, up to 10, that lead to the same place. Lean lists the places that all halves lead to and sees that no two agree. To keep the numbers small it looks only at their remainders after dividing by 2^61 - 1: what differs there differs for real. `../programs/remainders.py` made the table of remainders in `Counted.lean`; Lean checks the table, so nothing rests on that program.

**Axioms.** All four depend only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`; `Axioms.lean` prints them at each build. There is no `sorry` and no `native_decide`. The `#guard` lines in `Tests.lean` trust Lean's evaluator; no theorem rests on them.

**Not proved here:** that nothing shorter than 20 works for all shapes with four or more sides, what happens for triangles other than 13, 14, 15, and the tetrahedron. The paper, `../twenty-two-flips.pdf`, proves these without Lean.
