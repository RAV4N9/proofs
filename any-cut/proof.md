# Cut it any way you like: the proof

The theorem is Jin Akiyama's (2007). The proof below is our own wording. It uses the classical picture of a
solid that rolls over the plane.

## What is claimed

**The solid** S is one of these:

- a **pyramid** with four corners and four equal triangles as faces (all four congruent; the regular one is an example),
- a **sealed envelope**: two equal rectangles joined along the whole rim.

**The cut** G is a line on the surface, made of finitely many straight pieces, that may branch. It is connected, reaches all
four corners, and closes no ring. So G is a tree, drawn on the surface.

**Claim.** The surface, cut along G, opens into one flat piece P that nowhere lies on itself. Copies of P, moved only by
shifts and by half turns, cover the plane, and two copies meet only along their rims.

## 1. The print

Let U and V be two sides of a face that start at the same corner. For the envelope these are the two sides of the
rectangle. Take the grid of all points iU + jV with whole numbers i and j. For the pyramid, also draw the
diagonals from (i+1)U + jV to iU + (j+1)V, so that the plane is divided into triangles with sides U, V and U − V, like the
faces. For the envelope it is divided into rectangles.

Name the four corners of S by two bits, and let the corner (i mod 2, j mod 2) belong to the grid point iU + jV.

- *Pyramid.* The three corners of a triangle of the grid belong to three different corners of S, since the differences are
  (1,0), (0,1) and (1,1) mod 2. In a pyramid with four equal faces, opposite edges are equally long (say the
  faces have sides a, b, c, all different: each face has one edge of length a, so the two edges of length a share no face, and that means they are opposite; if two or three of
  the lengths are equal, the same counting works). So the names can be
  given in such a way that the two edges whose ends differ by (1,0) have the length of U, those that differ by (0,1) that of V, and those
  that differ by (1,1) that of U − V. Hence every triangle of the grid fits exactly on one face of S, corner on corner. Two
  triangles with a common side fit on different faces: their third corners have the two names that are left, and these differ.
- *Envelope.* The four corners of a rectangle of the grid belong to four different corners of S. Put the rectangle at
  (i, j) on the front if i + j is even and on the back if it is odd. It fits, corner on corner.

Together these fits give a map π from the plane to S, the *print*. Two neighbouring cells agree on their common side,
because they agree on its two ends. For the envelope, neighbours lie on different sides of the paper, which are joined there.
So π is continuous, and it keeps lengths within each cell and across the sides. (Rolling S over the paper gives exactly
this map: a tip over an edge keeps the two corners on the edge where they are. That rolling never leads to a contradiction is
`pyramid_fits` and `envelope_fits` in [Rolling.lean](lean/Rolling.lean). A real stamp prints the mirror image. That is the same
statement, seen from the back of the paper.)

## 2. When two points of the plane have the same print

Let Γ be the set of these motions: the shifts by 2iU + 2jV, and the half turns about the grid points iU + jV. Γ is a group. Every
motion in Γ keeps both bits of every grid point: a shift adds even numbers, and the half turn about (a, b) sends (i, j) to (2a − i, 2b − j).
So it takes cells to cells with the same corners of S, and π(g(p)) = π(p) for all g in Γ. (For the envelope: the half turn about (a, b)
sends the rectangle at (i, j) to the one at (2a − i − 1, 2b − j − 1), and i + j stays odd or even.)

Conversely, **if π(p) = π(q), then q = g(p) for some g in Γ.** It is enough to see that any two cells with the same face are related
by a motion in Γ that respects the corners. (A point on a side lies in two cells, one for each of the two faces that meet there. Choose the cells
of p and q with the same face.) *Pyramid:* The triangles that point one way and have the same three names differ by a shift in Γ.
The triangle (i, j), (i+1, j), (i, j+1) goes to (i, j), (i−1, j), (i, j−1) by the half turn about (i, j), and that one points the other way with the same names.
*Envelope:* The rectangles at (i, j) with i + j even are those with i, j both even, all related by shifts in Γ, and those with both odd,
to which a half turn leads. The same holds for i + j odd.

No motion in Γ except the one that moves nothing keeps a point fixed that is not a grid point: a shift fixes nothing, and a half
turn only its centre.

## 3. The opened piece

Take the corners away from S and the grid points from the plane. What is left of S is flat everywhere, also across the edges, and
by step 2 every small disc in it has as its preimage a family of separate equal discs, one for each motion in Γ. So π is a
covering of S without corners by the plane without grid points, and Γ moves the sheets.

Let D be the surface without the cut G. A tree on a sphere does not divide it, and what is left is an open disc. D contains no
corner, since G reaches all four. A disc has no holes, so the covering is trivial over it: the preimage of D consists of
separate pieces, each of which π maps exactly onto D, one to one and with all lengths kept, and Γ takes each of them to each other one by
exactly one motion.

Let P be one of these pieces. **P is the opened paper**: it is D, laid into the plane without stretching, and there is only one way to do that, up to a
motion. Since π is one to one on P, **P nowhere lies on itself**.

The pieces g(P), for g in Γ, are separate from each other. Together they fill everything except the preimage of G. That is a set of straight lines, only finitely
many in every bounded region. Each piece is as large as P, which is bounded, so only finitely many pieces come near any point. So the pieces with their
rims cover the plane, and two of them meet only along the
rims. All motions in Γ are shifts and half turns. ∎

## 4. Remarks

- **Why the cut must reach every corner.** The angles at a corner of S add up to 180 degrees: three different angles of the same
  triangle, or a right angle on the front and one on the back. Paper that lies flat has 360 around an inner point. So a
  corner inside the piece could not lie flat.
- **Where to turn.** Every point on the rim of P that was a corner of S is a grid point, so the half turn about it is in Γ. Trace P, turn it by half a turn about any mark of any copy, and
  go on: this gives all copies. For it is enough to reach the neighbour of P across any part e of the cut, and that goes from the loose ends of the tree G inwards. Let v be
  the end of e on the side that hangs beyond it. The rim of P comes along e to v, runs out and back along each other part f₁, …, fₘ of the cut at v, and returns along e.
  Let gᵢ be the motion in Γ that takes one side of fᵢ on the rim to the other. If v is no corner, the paper around v makes a full turn, and the motion for e is the product of the gᵢ
  (none at a loose end: a slit). If v is a corner, it makes half a turn, and a half turn about v comes on top. So by induction the motion for e is a product of half turns about marks of P.
- **Loose ends.** A branch of the cut that ends in the middle of a face is a slit in P. It changes nothing.
- **The three flat double triangles.** Two equal triangles joined along the rim, with angles 60, 60, 60 or 90, 45, 45 or 90, 60, 30, work in the
  same way, with turns by the double of these angles: the angle at every corner of S divides 360. We have not written that case out. It is Akiyama's result, and so is
  that these five families are all there is among convex solids, flat ones included. We did not check that.
- **Why a cube fails.** The angle at its corners is 270, which does not divide 360. Rolled around a point of squared paper, it comes back
  turned (`cube_comes_back_turned`), so there is no print and this proof fails. That the claim itself fails for the cube is shown by examples:
  [cuts.cpp](programs/cuts.cpp) finds cuts of a cube whose paper lies on itself.
