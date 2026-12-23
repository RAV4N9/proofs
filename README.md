# Small proofs

Six small pieces of mathematics that you can explain at a table, each with a full proof. A computer has checked most of them, and it takes one command to have yours check them again.

| | | How sure |
| --- | --- | --- |
| <picture><source media="(prefers-color-scheme: dark)" srcset="pictures/any-cut-dark.webp"><img src="pictures/any-cut-light.webp" width="150" height="150" alt="A paper pyramid with a crooked cut that joins its four corners"></picture> | **[Any cut](any-cut/)**<br>Cut a paper pyramid of four equal triangles open along any line that joins its four corners. It lies flat, and copies of the piece cover the floor without gaps. | Jin Akiyama's theorem of 2007, with our own wording of the proof. The rolling rule behind it is checked in Lean. |
| <picture><source media="(prefers-color-scheme: dark)" srcset="pictures/dinner-table-dark.webp"><img src="pictures/dinner-table-light.webp" width="150" height="150" alt="Twelve people around a round table"></picture> | **[The dinner table](dinner-table/)**<br>New neighbours for every course, and never the same one twice. How few people have to get up? At odd tables a pattern holds for 5, 7, 9, 11 and 13 people and is broken at 31. | Checked in Lean. We did not find the question asked before. One part is open. |
| <picture><source media="(prefers-color-scheme: dark)" srcset="pictures/counting-deck-dark.svg"><img src="pictures/counting-deck-light.svg" width="150" height="150" alt="Six coloured cards; the top one moves below the next card after the lowest of its colour"></picture> | **[The deck that learns to count](counting-deck/)**<br>Move the top card by one simple rule, again and again. The deck always ends in a loop, and the loop has 1, 2, 4, 8, 16, ... moves, never 3 and never 100. | Checked in Lean. Two conjectures from 2023; a French text proved them five weeks before ours. |
| <picture><source media="(prefers-color-scheme: dark)" srcset="pictures/twenty-two-flips-dark.webp"><img src="pictures/twenty-two-flips-light.webp" width="150" height="150" alt="A triangle and the chain of its mirror images"></picture> | **[Twenty-two flips](twenty-two-flips/)**<br>One list of 22 flips over its sides brings every triangle back to exactly where it began. No shorter list works for all of them. | Checked in Lean. Much of the argument is known, and the paper says which parts. |
| <picture><source media="(prefers-color-scheme: dark)" srcset="pictures/reverse-add-one-dark.webp"><img src="pictures/reverse-add-one-light.webp" width="150" height="150" alt="A ring of numbers joined by lines"></picture> | **[Reverse, add 1](reverse-add-one/)**<br>Write a three-digit number backwards, add 1, repeat. You meet all 1000 numbers from 000 to 999 before you are back. | Checked in Lean. It also settles a conjecture in the encyclopedia of integer sequences (A118510), as far as we know for the first time. |
| <picture><source media="(prefers-color-scheme: dark)" srcset="pictures/cloths-dark.webp"><img src="pictures/cloths-light.webp" width="150" height="150" alt="A small woven cloth with four crossings marked"></picture> | **[Cloths that hang together](cloths/)**<br>Weave threads over and under at random. When is it one cloth, and when does it lift apart into two? How many crossings can it not do without? | The main parts are checked in Lean, the rest is proved on paper. Some of it was known. |

## Read this first

**AI agents made all of this** in December 2026: Claude, and in parts Codex. They chose the questions and wrote the proofs, the programs and the texts. **No mathematician has read them.**

So how far can you trust it?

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

There is nothing else to download: the proofs use only what comes with Lean, version 4.37.1. Each folder takes less than a minute. The last lines show the axioms that the theorems rest on. They should be Lean's three standard ones or fewer: `propext`, `Classical.choice` and `Quot.sound`.

`./check.sh` does this for all six and also runs the programs, which test the claims without using the proofs. It needs Python 3 and a C++ compiler and takes a few minutes. GitHub runs it after every change.

## Licence

Texts, papers and pictures: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean files: [MIT](LICENSE-MIT.txt).
