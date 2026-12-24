# Small proofs

<picture><source media="(prefers-color-scheme: dark)" srcset="pictures/table-dark.svg"><img src="pictures/table-light.svg" width="100%" alt="A long table with six plates. On them: a paper pyramid with a crooked cut, a round table with guests, a deck of coloured cards, a triangle and its mirror image, a ring of crossing lines, a small woven cloth"></picture>

**Six small surprises from mathematics that you can explain at a table**, each with its proof. A computer has checked most of the proofs, and yours can [check them again](#check-it-yourself).

AI agents made all of this, and no mathematician has read it. [How far can you trust it?](#how-far-can-you-trust-it)

**Where to begin?** With a pencil at hand, try [Reverse, add 1](reverse-add-one/). With a pack of cards, try [the deck that learns to count](counting-deck/).

## [Any cut](any-cut/)

<a href="any-cut/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/any-cut-dark.svg"><img src="pictures/any-cut-light.svg" width="100%" alt="Left: a paper pyramid with a crooked, forked cut that joins its four corners. Right: the opened paper, one flat piece, and copies of it that cover the floor"></picture></a>

Cut a paper pyramid of four equal triangles open along any line that joins its four corners. It opens into one flat piece, and copies of that piece cover the floor without gaps.

**Proved on paper, in part checked in Lean.** The theorem is Jin Akiyama's, from 2007, with our own wording of the proof. Lean has checked the rolling rule behind it.

## [The dinner table](dinner-table/)

<a href="dinner-table/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/dinner-table-dark.svg"><img src="pictures/dinner-table-light.svg" width="100%" alt="Left: twelve people at a round table; arrows show where seven of them go. Right: the next course, where everybody has two new neighbours"></picture></a>

New neighbours for every course, and never the same one twice. How few people have to get up? At least half, every time; in the picture seven of twelve do. At odd tables from 5 to 15 people, half of them (rounded up) is not enough for the longest dinner. With 17 people it is.

**Checked in Lean**, but for the odd tables from 5 to 17: there programs tried every possibility, and found the dinner for 17. The question is older (a blog post of 2020 leaves it open), and so are parts of the answer. One part is still open.

## [The deck that learns to count](counting-deck/)

<a href="counting-deck/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/counting-deck-dark.svg"><img src="pictures/counting-deck-light.svg" width="100%" alt="A deck of seven coloured cards, drawn again after every move. After four moves it comes into a loop: 8 moves, and then the same 8 again"></picture></a>

Move the top card by one simple rule, again and again. The deck always ends in a loop, and the loop has 1, 2, 4, 8, 16, ... moves, never 3 and never 100. In the picture each column is the deck after one more move.

**Checked in Lean.** These were two conjectures from 2023. A French text proved them five weeks before ours.

## [Twenty-two flips](twenty-two-flips/)

<a href="twenty-two-flips/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/twenty-two-flips-dark.svg"><img src="pictures/twenty-two-flips-light.svg" width="100%" alt="A triangle and the 21 places it visits in a chain of 22 flips that ends where it began. Beside it the list of sides: a bcabc bcabc a cbacb cbacb"></picture></a>

One list of 22 flips over its sides brings every triangle back to exactly where it began. No shorter list works for all of them. The letters in the picture are the list, and a, b and c are the three sides.

**Checked in Lean.** Much of the argument is known, and the paper says which parts.

## [Reverse, add 1](reverse-add-one/)

<a href="reverse-add-one/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/reverse-add-one-dark.svg"><img src="pictures/reverse-add-one-light.svg" width="100%" alt="407 backwards is 704, plus 1 is 705; then 508, 806, 609 and so on. Beside it a ring of all 1000 numbers, each joined to the next by a line"></picture></a>

Write a three-digit number backwards, add 1, repeat. You meet all 1000 numbers from 000 to 999 before you are back. In the ring a line joins each number to the next one.

**Checked in Lean.** It also settles a conjecture in the encyclopedia of integer sequences ([A118510](https://oeis.org/A118510)), as far as we know for the first time.

## [Cloths that hang together](cloths/)

<a href="cloths/"><picture><source media="(prefers-color-scheme: dark)" srcset="pictures/cloths-dark.svg"><img src="pictures/cloths-light.svg" width="100%" alt="Left: a woven cloth of ten threads. Right: the same threads in the same order, but four of them have been lifted off in one piece"></picture></a>

Weave threads over and under at random. When is it one cloth, and when does it lift apart into two? The one in the picture looks like one cloth, but four of its threads lie on top of all the others. And how many crossings can a cloth not do without?

**The main parts are checked in Lean**, the rest is proved on paper. Some of it was known.

## Which question does each one answer?

| Folder | The question, as others have written it | Status |
|---|---|---|
| [reverse-add-one](reverse-add-one/) | The conjecture in [OEIS A118510](https://oeis.org/A118510) and [A118511](https://oeis.org/A118511) (N. J. A. Sloane, 2006): reverse the digits and add 1, and you always reach a cycle of length 9 | True, in every base; checked in Lean. We know of no earlier proof |
| [counting-deck](counting-deck/) | The two conjectures in [OEIS A360360](https://oeis.org/A360360) (P. von Brömssen, 2023): all cycles have a power of 2 as length, the longest 2^⌊(n−1)/2⌋ | True; first proved in a French text, here checked in Lean |
| [dinner-table](dinner-table/) | Round-table seatings without repeated neighbours (Lucas, Walecki): how few people must change places? | Answered but for one part, which is open; checked in Lean |
| [twenty-two-flips](twenty-two-flips/) | The shortest relation of the generic triangle group (after Isola and Piergallini) | 22; checked in Lean |
| [cloths](cloths/) | When does a woven fabric hang together (Clapham, 1980), and how often? | Partly known; the main parts checked in Lean |
| [any-cut](any-cut/) | Every development of a regular tetrahedron tiles the plane (Akiyama, 2007) | Known; our own wording of the proof |

## How far can you trust it?

**AI agents made all of this** in December 2026: Claude, and in parts Codex. They chose the questions and wrote the proofs, the programs and the texts. **No mathematician has read them.**

- **"Checked in Lean"** means that [Lean](https://lean-lang.org), a program that checks proofs step by step, accepts the proof. You don't have to trust the agents for that. You do have to check that the statement says what it should: every `lean` folder names the two short files to read.
- **"On paper"** means a written proof that only agents have checked.
- **"We did not find it"** means exactly that. We searched the web, arXiv and the [OEIS](https://oeis.org), not libraries. The deck shows how that can go: we learned of the earlier proof only after ours was finished. Every folder says what was known, and from whom.

If you find a mistake, or somebody who was first, please open an issue.

## Check it yourself

Install [Lean](https://lean-lang.org/install/), then choose a folder:

```sh
cd dinner-table/lean
lake build
```

There is nothing else to download, and each folder takes less than a minute. The proofs use only what comes with Lean, version 4.37.1. The last lines show the axioms that the theorems rest on: Lean's three standard ones or fewer (`propext`, `Classical.choice`, `Quot.sound`).

`./check.sh` does this for all six and also runs the programs, which test the claims without using the proofs. It needs Python 3 and a C++ compiler and takes a few minutes. GitHub runs it after every change.

## Licence

Texts, papers and pictures: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean files: [MIT](LICENSE-MIT.txt).
