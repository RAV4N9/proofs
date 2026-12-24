# Reverse, add 1

<picture><source media="(prefers-color-scheme: dark)" srcset="../pictures/reverse-add-one-dark.svg"><img src="../pictures/reverse-add-one-light.svg" width="100%" alt="407 backwards is 704, plus 1 is 705; then 508, 806, 609 and so on. Beside it a ring of all 1000 numbers, each joined to the next by a line"></picture>

Take a three-digit number, zeros in front included. Write it backwards and add 1. Do it again and again; after 999 comes 000.

    407 → 705 → 508 → 806 → 609 → ...

**You meet every number from 000 to 999 exactly once before you are back.** The same is true for any odd number of digits, but not for an even one.

## If zeros in front are dropped

Now 100 becomes 001, which is 1, and then 2. **Every number you start with ends in the same circle:** 2, 3, 4, 5, 6, 7, 8, 9, 10, and back to 2.

The [paper](reverse-add-one.pdf) proves this in every base, with the longest way into the circle and the average one. For numbers up to 1000 the longest way takes 19 steps.

## What was known

The encyclopedia of integer sequences lists the circle as a conjecture ([A118510](https://oeis.org/A118510), [A118511](https://oeis.org/A118511), 2006) and the longest way as a formula without a proof. We found no earlier proof of either. For adding 2, 4 or 16 instead of 1, others have proved in Lean that every walk ends in some loop; the paper says what our proof shares with theirs.

## What is checked

- **In [Lean](lean/) and on [paper](reverse-add-one.pdf):** when one loop visits every number, in every base; the circle; the longest way.
- **On [paper](reverse-add-one.pdf):** the lengths of all loops, the average way.

The [program](programs/reverse_add_one.py) tries the claims on millions of numbers.

## The conjecture in OEIS A118510

N. J. A. Sloane, 2006: "It is conjectured that S_m always reaches a cycle of length 9." (Start with m, reverse the digits, add 1, repeat.) **It is true,** and the [paper](reverse-add-one.pdf) and the [Lean files](lean/) prove it: every start reaches the cycle 2, 3, ..., 10. Theorems for the longest walk (A118510, A118511) and for any base b, where the cycle is 2, 3, ..., b, are there too.

**In the encyclopedia:** [A118510](https://oeis.org/A118510), [A118511](https://oeis.org/A118511), [A117230](https://oeis.org/A117230) (the walk from 1), [Sequences of RADD type](https://oeis.org/wiki/Sequences_of_RADD_type) ("reverse and add"). The paper has the full list of references.

---

One of six [small proofs](../README.md). AI agents made this folder, and no mathematician has read it: [how far can you trust it?](../README.md#how-far-can-you-trust-it)
