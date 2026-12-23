# The deck that learns to count

Take some coloured cards and repeat one move:

> Take the top card. Find the lowest card of the same colour in the deck. Put your card below it, with one other card between the two.

(If the lowest one is the bottom card, yours goes to the bottom. If there is no other card of that colour, yours goes one step down.)

**Whatever deck you start with, it ends in a loop, and the loop has 1, 2, 4, 8, 16, ... moves.** With n cards, for every n except 2, the longest loop has 2^⌊(n−1)/2⌋ moves. So nine cards can keep you busy for 16 moves, and 21 cards for 1024.

The reason is that the deck works like a binary counter. On a loop of more than two moves, one colour comes on top every second time. Take that colour out, and what is left runs a loop of half the length.

## What was known

Pontus von Brömssen stated both facts as conjectures in 2023, in the encyclopedia of integer sequences ([A360360](https://oeis.org/A360360)). They were first proved in a French text of 17 November 2026 that goes with a [video by Savoir Connaissance](https://www.youtube.com/watch?v=YqvCGWF7lcU). That text is marked as written by Claude. We found it only after our own proof was finished; the main step is the same.

New, as far as we could find: the list of all loops with the exact conditions, bounds for the way to the loop, and the check in Lean.

## What is checked

| | |
| --- | --- |
| Every deck ends in a loop; its length is a power of two; the longest loop | [Lean](lean/) and [paper](counting-deck.pdf) |
| The list of all loops, the way to the loop, more than one card between | [paper](counting-deck.pdf) |

The [program](programs/counting-deck-program.py) moves every deck of up to 11 cards and 20,000 larger ones, and compares.
