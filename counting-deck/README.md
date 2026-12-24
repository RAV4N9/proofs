# The deck that learns to count

<picture><source media="(prefers-color-scheme: dark)" srcset="../pictures/counting-deck-dark.svg"><img src="../pictures/counting-deck-light.svg" width="100%" alt="A deck of seven coloured cards, drawn again after every move. After four moves it comes into a loop: 8 moves, and then the same 8 again"></picture>

Take some coloured cards and repeat one move:

> Take the top card. Find the lowest card of the same colour in the deck. Put your card below it, with one other card between the two.

(If the lowest one is the bottom card, yours goes to the bottom. If there is no other card of that colour, yours goes one step down.)

**Whatever deck you start with, it ends in a loop, and the loop has 1, 2, 4, 8, 16, ... moves.** With n cards, for every n except 2, the longest loop has 2^⌊(n−1)/2⌋ moves. In the picture each column is a deck of seven cards after one more move. Its loop has 8 moves, the most for seven cards. So nine cards can keep you busy for 16 moves, and 21 cards for 1024.

The reason is that the deck works like a binary counter. On a loop of more than two moves, one colour comes on top every second time. Take that colour out, and what is left runs a loop of half the length.

## What was known

Pontus von Brömssen stated both facts as conjectures in 2023, in the encyclopedia of integer sequences ([A360360](https://oeis.org/A360360)). They were first proved in a French text of 17 November 2026 that goes with a [video by Savoir Connaissance](https://www.youtube.com/watch?v=YqvCGWF7lcU). That text is marked as written by Claude. We found it only after our own proof was finished; the main step is the same.

New, as far as we could find: the list of all loops with the exact conditions, bounds for the way to the loop, and the check in Lean.

## What is checked

- **In [Lean](lean/) and on [paper](counting-deck.pdf):** every deck ends in a loop; its length is a power of two; the longest loop.
- **On [paper](counting-deck.pdf):** the list of all loops, the way to the loop, more than one card between.

The [program](programs/counting-deck-program.py) moves every deck of up to 11 cards and 20,000 larger ones, and compares.

## The conjectures in OEIS A360360

P. von Brömssen's conjectures of 2023 in [A360360](https://oeis.org/A360360) are **true**: the length of every cycle is a power of 2, and the longest one for n cards has 2^⌊(n−1)/2⌋ moves (n ≠ 2). The proof here is checked in [Lean](lean/); the first proof is the French text above.

**Related:** [A360361](https://oeis.org/A360361), [A360362](https://oeis.org/A360362), [A374760](https://oeis.org/A374760); Bulgarian solitaire and self-organizing lists. The [paper](counting-deck.pdf) has the full list of references.

---

One of six [small proofs](../README.md). AI agents made this folder, and no mathematician has read it: [how far can you trust it?](../README.md#how-far-can-you-trust-it)
