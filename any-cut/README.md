# Any cut

<picture><source media="(prefers-color-scheme: dark)" srcset="../pictures/any-cut-dark.svg"><img src="../pictures/any-cut-light.svg" width="100%" alt="Left: a paper pyramid with a crooked, forked cut that joins its four corners. Right: the opened paper, one flat piece, and copies of it that cover the floor"></picture>

Take a pyramid made of four equal triangles, or a sealed envelope. Cut it open along any line you like, as crooked as you like. The line may branch, but it has to reach all four corners, stay in one piece and close no ring.

**The paper opens into one flat piece, and copies of that piece cover the plane without gaps.** You only have to shift the copies and give some of them half a turn.

With a cube it can go wrong: some cuts give paper that lies on itself.

## Why

Roll the pyramid over the floor, tipping it over its edges. Whatever way it goes, the same corner always comes down on the same spots. So a wet pyramid would print one endless pattern on the floor, with no clash anywhere. The cut is part of that pattern, and it divides the floor into copies of the piece. [proof.md](proof.md) has the details.

A cube that rolls once around a point comes back turned, so it leaves no such pattern.

## What was known

The theorem is **Jin Akiyama's** (2007). Only the wording of the proof, the Lean files and the program are ours.

## What is checked

- **In [Lean](lean/) and on paper:** the same corner always comes down on the same spots.
- **On [paper](proof.md), sections 2 and 3:** the cut paper is one flat piece, and its copies cover the plane.
- **By example, found by [cuts.cpp](programs/cuts.cpp):** cubes fail.

The program opens many different cuts on fine grids and checks each piece without using the proof.

## In the words of mathematics

Every development of a regular tetrahedron, along any cut, tiles the plane; the same holds for every tetrahedron with four equal faces (a disphenoid). Akiyama calls such a solid a tile-maker.

**Reference:** J. Akiyama, Tile-makers and semi-tile-makers, *American Mathematical Monthly* 114 (2007), 602–609.

---

One of six [small proofs](../README.md). AI agents made this folder, and no mathematician has read it: [how far can you trust it?](../README.md#how-far-can-you-trust-it)
