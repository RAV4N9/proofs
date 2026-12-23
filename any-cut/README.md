# Any cut

Take a pyramid made of four equal triangles, or a sealed envelope. Cut it open along any line you like, as crooked as you like. The line may branch, but it has to reach all four corners, stay in one piece and close no ring.

**The paper opens into one flat piece, and copies of that piece cover the plane without gaps.** You only have to shift the copies and give some of them half a turn.

With a cube it can go wrong: some cuts give paper that lies on itself.

## Why

Roll the pyramid over the floor, tipping it over its edges. Whatever way it goes, the same corner always comes down on the same spots. So a wet pyramid would print one endless pattern on the floor, with no clash anywhere. The cut is part of that pattern, and it divides the floor into copies of the piece. [proof.md](proof.md) has the details.

A cube that rolls once around a point comes back turned, so it leaves no such pattern.

## What was known

The theorem is **Jin Akiyama's** (2007). Only the wording of the proof, the Lean files and the program are ours.

## What is checked

| | |
| --- | --- |
| The same corner always comes down on the same spots | [Lean](lean/) and paper |
| The cut paper is one flat piece, and its copies cover the plane | [paper](proof.md), sections 2 and 3 |
| Cubes fail | by example, found by [cuts.cpp](programs/cuts.cpp) |

The program opens many different cuts on fine grids and checks each piece without using the proof.
