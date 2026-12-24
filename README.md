# Small proofs

[![The check of every proof](https://github.com/RAV4N9/proofs/actions/workflows/check.yml/badge.svg)](https://github.com/RAV4N9/proofs/actions/workflows/check.yml)

<picture><source media="(prefers-color-scheme: dark)" srcset="pictures/table-dark.svg"><img src="pictures/table-light.svg" width="100%" alt="A long table with six plates. On them: a paper pyramid with a crooked cut, a round table with guests, a deck of coloured cards, a triangle and its mirror image, a ring of crossing lines, a small woven cloth"></picture>

**Six theorems with full proofs, most of them checked step by step in [Lean](https://lean-lang.org).** One settles a conjecture that has stood in the encyclopedia of integer sequences since 2006. One answers a question about round tables that we found asked, but nowhere answered. All six are about things you can try with your hands.

**New, as far as we could find out**

- **[The dinner table](#the-dinner-table).** How few people must change chairs so that nobody ever has the same neighbour twice? The full answer for even tables, and 17 as the first odd table where half of the people, rounded up, are enough. *Lean; the odd tables from 5 to 17 by program.*
- **[Reverse, add 1](#reverse-add-1).** N. J. A. Sloane's conjecture of 2006 ([OEIS A118510](https://oeis.org/A118510)) is true, and in every base. *Lean.*

**New in part**

- **[Twenty-two flips](#twenty-two-flips).** The shortest list of flips that brings every triangle home has 22. Much of the argument was known; we did not find the number. *Lean, in part on paper.*
- **[Cloths that hang together](#cloths-that-hang-together).** Which primes divide the number of woven cloths, and when a random one holds. The count itself was known. *Lean, in part on paper.*
- **[The deck that learns to count](#the-deck-that-learns-to-count).** P. von Brömssen's two conjectures of 2023 ([OEIS A360360](https://oeis.org/A360360)) are true. A French text proved them five weeks before us; the list of all loops and the check in Lean are ours. *Lean.*

**Known, with our own proof**

- **[Any cut](#any-cut).** However you cut a paper pyramid open, copies of the piece tile the floor (Jin Akiyama, 2007). *Paper, in part Lean.*

Made by AI agents, and not yet read by a mathematician: [how far can you trust it?](#how-far-can-you-trust-it)

**Two problems are still [open](#open-problems),** and you can help with both.

## [The dinner table](dinner-table/)

<a href="dinner-table/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/dinner-table-dark.svg"><img src="pictures/dinner-table-light.svg" width="100%" alt="Left: twelve people at a round table; arrows show where seven of them go. Right: the next course, where everybody has two new neighbours"></picture></a>

New neighbours for every course, and never the same one twice. At least half of the people have to get up each time. At an even table exactly half gives a short dinner, and one person more makes it as long as any dinner can be. In the picture seven of twelve get up.

At an odd table, half of the people (rounded up) is not enough for the longest dinner with 5, 7, 9, 11, 13 or 15 people. **With 17 it is.** The question was put in a blog post of 2020; parts of the answer are older.

## [Reverse, add 1](reverse-add-one/)

<a href="reverse-add-one/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/reverse-add-one-dark.svg"><img src="pictures/reverse-add-one-light.svg" width="100%" alt="407 backwards is 704, plus 1 is 705; then 508, 806, 609 and so on. Beside it a ring of all 1000 numbers, each joined to the next by a line"></picture></a>

Write a number backwards, add 1, repeat. **Every number you start with ends in the same circle:** 2, 3, 4, 5, 6, 7, 8, 9, 10, and back to 2. That was the conjecture. The paper also has the longest way into the circle, and all of it in every base.

If you keep the zeros in front, three digits take you through all 1000 numbers from 000 to 999 before you are back. In the ring a line joins each number to the next one.

## [Twenty-two flips](twenty-two-flips/)

<a href="twenty-two-flips/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/twenty-two-flips-dark.svg"><img src="pictures/twenty-two-flips-light.svg" width="100%" alt="A triangle and the 21 places it visits in a chain of 22 flips that ends where it began. Beside it the list of sides: a bcabc bcabc a cbacb cbacb"></picture></a>

One list of 22 flips over its sides brings every triangle back to exactly where it began, and no shorter list works for all of them. The letters in the picture are the list, and a, b and c are the three sides. For shapes with four or more sides 20 flips are enough.

## [Cloths that hang together](cloths/)

<a href="cloths/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/cloths-dark.svg"><img src="pictures/cloths-light.svg" width="100%" alt="Left: a woven cloth of ten threads. Right: the same threads in the same order, but four of them have been lifted off in one piece"></picture></a>

Weave threads over and under at random. When is it one cloth, and when does it lift apart into two? The one in the picture looks like one cloth, but four of its threads lie on top of all the others. The paper finds prime numbers that always divide the count, how likely a random cloth holds, and which shape gives it the best chance.

## [The deck that learns to count](counting-deck/)

<a href="counting-deck/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/counting-deck-dark.svg"><img src="pictures/counting-deck-light.svg" width="100%" alt="A deck of seven coloured cards, drawn again after every move. After four moves it comes into a loop: 8 moves, and then the same 8 again"></picture></a>

Move the top card by one simple rule, again and again. The deck always ends in a loop, and the loop has 1, 2, 4, 8, 16, ... moves, never 3 and never 100. In the picture each column is the deck after one more move.

## [Any cut](any-cut/)

<a href="any-cut/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/any-cut-dark.svg"><img src="pictures/any-cut-light.svg" width="100%" alt="Left: a paper pyramid with a crooked, forked cut that joins its four corners. Right: the opened paper, one flat piece, and copies of it that cover the floor"></picture></a>

Cut a paper pyramid of four equal triangles open along any line that joins its four corners. It opens into one flat piece, and copies of that piece cover the floor without gaps. The theorem is Akiyama's; the wording of the proof is ours, and Lean has checked the rolling rule behind it.

## Open problems

1. **The dinner table: does it work at every odd table from 17 on?** For 19, 21, 23, 25, 27 and 29 people nobody knows yet. One dinner settles a table, and a short program can check it: [table17.py](dinner-table/programs/table17.py) shows the form. We would also like a proof for 11, 13 and 15 that a person can read.
2. **The cloths: are these all the primes?** We know which primes divide every number in a row of the table. By computer there are no others up to 5999 threads. We have no proof.

If you have found something, [open an issue](https://github.com/RAV4N9/proofs/issues/new/choose). [CONTRIBUTING.md](CONTRIBUTING.md) says what helps most.

## How far can you trust it?

**AI agents did the work** in December 2026: Claude, and in parts Codex. They chose the questions and wrote the proofs, the programs and the texts. Alexander Polikarpov publishes them and answers for them. **No mathematician has read them yet.**

- **"Checked in Lean"** means that [Lean](https://lean-lang.org), a program that checks proofs step by step, accepts the proof. You don't have to trust the agents for that. You do have to check that the statement says what it should: every `lean` folder names the two short files to read.
- **"On paper"** means a written proof that only agents have checked.
- **"We did not find it"** means exactly that. We searched the web, arXiv and the [OEIS](https://oeis.org), not libraries. The deck shows how that can go: we learned of the earlier proof only after ours was finished. Every folder says what was known, and from whom.

If you find a mistake, or somebody who was first, please [tell us](https://github.com/RAV4N9/proofs/issues/new/choose). That is the most useful thing you can do here.

## Check it yourself

Install [Lean](https://lean-lang.org/install/), then choose a folder:

```sh
cd dinner-table/lean
lake build
```

There is nothing else to download, and each folder takes less than a minute. The proofs use only what comes with Lean, version 4.37.1. The last lines show the axioms that the theorems rest on: Lean's three standard ones or fewer (`propext`, `Classical.choice`, `Quot.sound`).

`./check.sh` does this for all six and also runs the programs, which test the claims without using the proofs. It needs Python 3 and a C++ compiler and takes a few minutes. GitHub runs it after every change.

## Cite it

GitHub's button "Cite this repository" gives you the reference, from [CITATION.cff](CITATION.cff). For a single result please name its folder too.

## Licence

Texts, papers and pictures: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean files: [MIT](LICENSE-MIT.txt).
