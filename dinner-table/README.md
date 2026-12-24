# The dinner table

<picture><source media="(prefers-color-scheme: dark)" srcset="../pictures/dinner-table-dark.svg"><img src="../pictures/dinner-table-light.svg" width="100%" alt="Left: twelve people at a round table; arrows show where seven of them go. Right: the next course, where everybody has two new neighbours"></picture>

Friends sit at a round table and have a dinner of several courses. Between two courses some of them get up and change chairs. **Nobody may ever have the same neighbour twice.** How few people have to get up, and how long can the dinner last? In the picture seven of twelve change chairs.

- **At least half must get up each time.** If two neighbours both stayed, they would be neighbours again.
- **With exactly half, at an even table, it is a short dinner:** n/4 courses at most, rounded down. Every second person moves four chairs on, always the same ones.
- **One more person makes it about twice as long.** Then the dinner lasts as long as any dinner can: (n − 2)/2 courses. Twelve people with six on their feet get three courses, with seven they get five.

## The pattern that breaks at 31

At an odd table, can half of the people, rounded up, be enough for the longest dinner? A computer tried everything for 5, 7, 9, 11 and 13 people. Each time the answer is no, and the dinner is one course short. For seven people there is [a short reason](proof.md#seven-people-why-it-stops-at-two); for 9, 11 and 13 we know none.

**With 31 people it is possible:** 15 courses, 16 people on their feet each time, and in the end everybody has sat next to everybody. We also found such dinners for 35 and 39 people.

**Open:** what is the smallest odd table, from five people on, where it works? It is one of 15, 17, 19, 21, 23, 25, 27, 29 and 31. If you find a dinner for one of these, please open an issue.

## What was known

The longest dinner, without counting who gets up, is old: Édouard Lucas asks for it in his *Récréations mathématiques*, with children who dance in a ring, and gives a zigzag by Walecki that solves it. In his rings of boys and girls who take turns, the boys stand still and the girls move on: that is our dinner with exactly half on their feet, for tables with 4, 8, 12, ... people.

**Our question has been asked before.** [A blog post of 2020](https://ongspxm.gitlab.io/blog/2020/03/tickler-seating-arrangement/) wants as few people as possible to move in each turn, and leaves that "for another day". Papers on *labeled packings* ask something close: how many people can keep their chair for the whole dinner? One of them, [from 2013](https://ajc.maths.uq.edu.au/pdf/57/ajc_v57_p109.pdf), already has the reason why at least half must get up, and most of the second course. We did not find an answer for the longest dinner, nor the dinner for 31.

## What is checked

- **In [Lean](lean/) and on [paper](proof.md):** at least half; the longest dinners with half and with one more; the second course; 31 people.
- **By program, [table31.py](programs/table31.py):** 35 and 39 people.
- **By program, which tried every possibility:** at the odd tables from 5 to 13 people, half of them (rounded up) is not enough for the longest dinner.

[dinner.py](programs/dinner.py) and [longest.cpp](programs/longest.cpp) know only the rules of the dinner, not the proofs. [search31.cpp](programs/search31.cpp) found the dinner for 31.

## In the words of mathematics

n people at a round table, seated again and again so that nobody has the same neighbour twice: these are edge-disjoint Hamiltonian cycles of the complete graph, and for an odd number of people a longest dinner is a Hamiltonian decomposition of it. Walecki's is one, but not the one for 31 people. The question here is how few vertices must change their place from one cycle to the next.

**References:**

- É. Lucas, *Récréations mathématiques*, volume 2, second edition, 1896, "Les rondes enfantines" (with Walecki's zigzag) and "Les rondes alternées", pages 168–170.
- E. Duchêne, H. Kheddouci, R. J. Nowakowski and M. A. Tahraoui, [Labeled packings of graphs](https://ajc.maths.uq.edu.au/pdf/57/ajc_v57_p109.pdf), *Australasian Journal of Combinatorics* 57 (2013), 109–126.
- A. Joffard and H. Kheddouci, [Labeled packing of cycles and circuits](https://arxiv.org/abs/1805.06171), *Discussiones Mathematicae Graph Theory* 42 (2022), 443–469.
- B. Alspach, The wonderful Walecki construction, *Bulletin of the Institute of Combinatorics and its Applications* 52 (2008), 7–20.
- Relatives with other rules: the [Oberwolfach problem](https://en.wikipedia.org/wiki/Oberwolfach_problem) (several tables) and the [social golfer problem](https://en.wikipedia.org/wiki/Social_golfer_problem).

---

One of six [small proofs](../README.md). AI agents made this folder, and no mathematician has read it: [how far can you trust it?](../README.md#how-far-can-you-trust-it)
