# Proofs in Lean

Machine-checked proofs about the walk "write the number backwards, add 1". 
Core Lean only; there is no Mathlib and nothing to download but Lean itself.

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```
lake build            # checks every proof, runs Tests.lean, prints the axioms (under a minute)
```

To print the axioms again after a build: `lake env lean Axioms.lean`.

## What to read first

A proof that Lean accepts still has to say the right thing, so read the definitions and the statements; the proofs can be
skipped.

1. `Reverse/Defs.lean`, then `Reverse/Statements.lean`. For the longest walk, `Reverse/LongestDefs.lean`, then
   `Reverse/LongestStatement.lean`.
2. `Tests.lean`: small cases found by running the definitions, without using a theorem.

The other files are proofs.

## Reverse the digits, add 1

| Theorem | In a sentence |
| --- | --- |
| `three_digits` | From 000, or any other start, "write the three digits backwards, add 1" (after 999 comes 000) visits all 1000 numbers once and returns. |
| `odd_length_even_base` | The same for any odd number of digits in any even base. |
| `mixed_radices` | The same when each digit has a radix of its own, the radices read the same from both ends and the middle one is even. |
| `mixed_radices_iff` | With at least one pair of outer digits, all outer radices at least 2, this happens only when the middle radix is even. Middle radix 1 stands for an even number of digits. |
| `single_cycle_iff` | In one base `b >= 2` with `n >= 2` digits: one single cycle exactly when `n` is odd and `b` is even. |
| `zeros_dropped` | With leading zeros dropped, in any base `b >= 2`, every start from 1 up reaches 2 and then goes round `2, 3, ..., b` for ever. |
| `longest_walk` | With leading zeros dropped, in any base `b >= 2`: every start from 1 to `b^n` is in that cycle after at most `W` steps, where `W` is `(b-1)n` for even `n` and `(b-1)(n-1)+1` for odd `n`. The start `b^(n-1)+1` (for `n = 1`: the start 1) needs exactly `W` steps, and every smaller one needs fewer. |
| `enters_unique` | The number of steps until a walk is in the cycle for the first time is unique, so `longest_walk` speaks of one number. |

## Axioms

Every theorem in the tables depends on Lean's three standard axioms and no others: `propext`, `Classical.choice`,
`Quot.sound`. `Axioms.lean` prints them at each build. There is no `sorry` and no `native_decide`. The `#guard`
lines in `Tests.lean` do trust Lean's evaluator; no theorem rests on them.

## Not proved here

- About "reverse, add 1": the exact number of loops, the length of the loop through 0 and the list of all numbers with a longest walk.
  These are proved by hand, in the note `reverse-add-one.pdf`.
