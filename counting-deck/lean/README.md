# A deck that learns to count: proofs in Lean

Core Lean 4.37.1 only; there is no Mathlib and nothing to download but Lean itself.

    lake build        # checks every proof, runs the small tests, prints the axioms (a few seconds)

A proof that Lean accepts still has to say the right thing. So read `Deck/Defs.lean`, then `Deck/Statements.lean`; the rest is proof and can be skipped.

| Theorem | In a sentence |
| --- | --- |
| `every_deck_ends_in_a_loop` | Whatever the deck, after some moves it is on a loop. |
| `loop_is_power_of_two` | The length of every loop is a power of two. |
| `longest_loop` | For every number n of cards except 2, some deck of n cards is on a loop of 2^⌊(n-1)/2⌋ moves, and none is on a longer one. |
| `longest_loop_two` | With two cards the longest loop has 2 moves. |

**Known before.** Both statements about the lengths are conjectures by Pontus von Brömssen (OEIS A360360). They were first proved in a French text of 17 November 2026 by the YouTube channel Savoir Connaissance (https://www.youtube.com/watch?v=YqvCGWF7lcU), without a proof assistant and in a sharper form: a loop on which k colours come on top has 2^(k-1) moves. These files are a formal version of our own, second proof and do not contain the sharper form.

**The rule in Lean.** `move` puts a further card with the colour of the top card below the bottom-most card of that colour, one other card between them, and then takes the top card away. That is the same as moving the top card. `Tests.lean` compares it with the two worked examples in the OEIS entries A360360 and A360361.

**Axioms.** All four depend only on Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`; `Axioms.lean` prints them at each build. There is no `sorry` and no `native_decide`. The `#guard` lines in `Tests.lean` trust Lean's evaluator; no theorem rests on them.

**Not proved here:** the list of all loops and what follows from it (how many loops there are, how many colours a loop needs, which colour is on top when), the lower bounds for the way to the loop, and the rule with more or fewer than one card between. The paper `counting-deck.pdf` proves these without Lean.
