# Reverse, add 1

Take a three-digit number, zeros in front included. Write it backwards and add 1. Do it again and again; after 999 comes 000.

    407 → 705 → 508 → 806 → 609 → ...

**You meet every number from 000 to 999 exactly once before you are back.** The same is true for any odd number of digits, but not for an even one.

## If zeros in front are dropped

Now 100 becomes 001, which is 1, and then 2. **Every number you start with ends in the same circle:** 2, 3, 4, 5, 6, 7, 8, 9, 10, and back to 2.

The [paper](reverse-add-one.pdf) proves this in every base, with the longest way into the circle and the average one. For numbers up to 1000 the longest way takes 19 steps.

## What was known

The encyclopedia of integer sequences lists the circle as a conjecture ([A118510](https://oeis.org/A118510), [A118511](https://oeis.org/A118511), 2006) and the longest way as a formula without a proof. We found no earlier proof of either. For adding 2, 4 or 16 instead of 1, others have proved in Lean that every walk ends in some loop; the paper says what our proof shares with theirs.

## What is checked

| | |
| --- | --- |
| When one loop visits every number, in every base; the circle; the longest way | [Lean](lean/) and [paper](reverse-add-one.pdf) |
| The lengths of all loops, the average way | [paper](reverse-add-one.pdf) |

The [program](programs/reverse_add_one.py) tries the claims on millions of numbers.
