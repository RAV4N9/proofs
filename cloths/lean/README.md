# Proofs in Lean

Machine-checked proofs about cloths that hang together. 
Core Lean only; there is no Mathlib and nothing to download but Lean itself.

## Build

With [elan](https://github.com/leanprover/elan) installed, in this folder:

```
lake build            # checks every proof, runs Tests.lean, prints the axioms (under a minute)
lake exe count 4 4    # lists all 65536 cloths with 4 warps and 4 wefts: s 4 4 = 22730 (some seconds)
```

To print the axioms again after a build: `lake env lean Axioms.lean`.

## What to read first

A proof that Lean accepts still has to say the right thing, so read the definitions and the statements; the proofs can be
skipped.

1. `Cloth/Defs.lean`, then `Cloth/Statements.lean`. Every theorem about cloths rests on that one definitions file.
2. `Tests.lean`: small cases found by running the definitions, without using a theorem.

The other files are proofs.

## Cloths

A cloth with `m` warps and `n` wefts says at each crossing whether the warp lies over the weft. It **hangs together**
when no set of threads, neither empty nor all, lies on top of all the others wherever they cross. `s m n` counts the
cloths that hang together.

| Theorem | In a sentence |
| --- | --- |
| `hangsTogether_iff_connected` | A cloth hangs together exactly when one can go from every thread to every other by steps from a thread to one it lies over. |
| `prime_divides` | If `p` is prime and `p - 1` divides `m - 1`, then `p` divides `s m n` (for `m, n >= 1`). |
| `D_divides` | For `m >= 2`, the product `D m` of all these primes divides `s m n` (for `n >= 1`). `D 1` is 1. |
| `recurrence` | For `(m, n)` other than `(0, 0)`, the sum over `0 <= i <= m`, `0 <= j <= n` of `C(m,i) C(n,j) signed(i,j) 2^((m-i)(n-j))` is 0. Here `signed(i,j)` is `-s(i,j)` inside the table, `(-1)^i` for `j = 0` and `(-1)^j` for `i = 0`. |
| `recurrence_determines` | Any table with that border that satisfies the recurrence is `-s` inside. |
| `s_2_2`, `s_2_3`, `s_3_3`, `s_3_4`, `s_4_4`, `s_5_5` | The values 2, 6, 102, 906, 22730 and 17564070, from the recurrence. |
| `loadBearing_no_loop` | A crossing is load-bearing when flipping it makes the cloth fall apart. In a cloth that hangs together, with at least three threads each way, these crossings close no loop. |
| `loadBearing_count` | So there are at most `m + n - 1` of them. |
| `loadBearing_bound_reached` | For all `m, n >= 2` some cloth that hangs together has `m + n - 1` of them. |
| `loadBearing_two_warps` | With two warps every crossing of a cloth that hangs together is load-bearing, so "at least three" is needed. |

## Axioms

Every theorem in the tables depends on Lean's three standard axioms and no others: `propext`, `Classical.choice`,
`Quot.sound`. `Axioms.lean` prints them at each build. There is no `sorry` and no `native_decide`. The `#guard`
lines in `Tests.lean` and the `count` program do trust Lean's evaluator; no theorem rests on them.

## Not proved here

- That `D m` is the greatest common divisor of row `m`. Only "divides" is proved.
- The generating function behind the recurrence. The recurrence is stated and proved as finite sums.
