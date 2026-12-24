# Cloths that hang together

<picture><source media="(prefers-color-scheme: dark)" srcset="../pictures/cloths-dark.svg"><img src="../pictures/cloths-light.svg" width="100%" alt="Left: a woven cloth of ten threads. Right: the same threads in the same order, but four of them have been lifted off in one piece"></picture>

Lay some threads side by side and others across them. At every crossing one of the two lies on top. If some of the threads lie on top of all the others wherever they cross, you can lift them off, and it was never one cloth. Otherwise it **hangs together**. The one in the picture does not: four of its ten threads lift off.

- **How many do?** With four threads each way there are 65,536 cloths, and 22,730 of them hang together. A simple rule gives the number for every size.
- **Which crossings can it not do without?** Swap the two threads at one crossing, and the cloth may fall apart. Mark all crossings like that and join them along the threads. With at least three threads each way **the marks never close a loop**. So a cloth with m and n threads has at most m + n − 1 of them.
- **What about a random cloth?** Almost every large square one hangs together. A long narrow one almost surely falls apart. For a given number of threads one way, the [paper](cloths.pdf) finds the number of threads the other way that gives the best chance.
- **A surprise:** if p is a prime number and p − 1 divides m − 1, then p divides the number of cloths with m threads one way, whatever the number of threads the other way.

## What was known

The question itself, a test for one cloth (Clapham, 1980), a formula for the count, and in the language of graphs also that the marks close no loop (Ok, 2015). We did not find the prime numbers, the results on random cloths or the best number of threads stated before. The methods are standard. "Related work" in the paper has the sources.

## What is checked

- **In [Lean](lean/) and on [paper](cloths.pdf):** the rule for the count, the marks without a loop, the prime numbers.
- **On [paper](cloths.pdf), one step with a finite exact computation:** random cloths, the best number of threads, endless cloths.

**Open:** whether these primes are all that a whole row has in common. It is true for m up to 5999, by computer.

The [programs](programs/) count cloths without using the proofs.

## In the words of mathematics

When does a woven fabric hang together? The fabrics are the strongly connected orientations of the complete bipartite graph K(m, n). A weaker condition, that no single thread lies loose, is counted in [A283624](https://oeis.org/A283624) and [A283654](https://oeis.org/A283654); the numbers here are smaller.

**References:** C. R. J. Clapham, When a fabric hangs together, *Bulletin of the London Mathematical Society* 12 (1980), 161–164. B. Grünbaum, G. C. Shephard, Satins and twills: an introduction to the geometry of fabrics, *Mathematics Magazine* 53 (1980), 139–161. The [paper](cloths.pdf) has the others.

---

One of six [small proofs](../README.md). AI agents made this folder, and no mathematician has read it: [how far can you trust it?](../README.md#how-far-can-you-trust-it)
