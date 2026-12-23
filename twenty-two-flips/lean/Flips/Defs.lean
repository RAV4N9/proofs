/-
What the claims are about. Read this file and Statements.lean; the rest is proof.
-/
namespace Flips
open Lean.Grind

/-- A point of the plane: two coordinates in a number system `R` (think of the real numbers). -/
abbrev Point (R : Type) := R × R

/-- The square of the distance between two points. -/
def dist2 {R : Type} [Field R] (P Q : Point R) : R :=
  (Q.1 - P.1) * (Q.1 - P.1) + (Q.2 - P.2) * (Q.2 - P.2)

/-- The mirror image of `X` in the straight line through `P` and `Q`. -/
def mirror {R : Type} [Field R] (P Q X : Point R) : Point R :=
  let dx := Q.1 - P.1
  let dy := Q.2 - P.2
  let k := 2 * ((X.1 - P.1) * dy - (X.2 - P.2) * dx) / dist2 P Q
  (X.1 - k * dy, X.2 + k * dx)

/-- A shape says where each of its corners lies. `I` is the set of names of the corners. -/
abbrev Shape (I R : Type) := I → Point R

/-- A side is named by the two corners it joins. -/
abbrev Side (I : Type) := I × I

/-- Flip a shape over one of its own sides, where that side lies now: every corner goes to its
mirror image in the line through that side. -/
def flip {I R : Type} [Field R] (T : Shape I R) (s : Side I) : Shape I R :=
  fun i => mirror (T s.1) (T s.2) (T i)

/-- Do the flips of a list, one after the other. -/
def run {I R : Type} [Field R] (T : Shape I R) (w : List (Side I)) : Shape I R :=
  w.foldl flip T

/-- The list never names the same side twice in a row, so no flip undoes the one before it. -/
def NoUndo {S : Type} : List S → Prop
  | [] => True
  | [_] => True
  | x :: y :: w => x ≠ y ∧ NoUndo (y :: w)

/-- The recipe with 22 flips: a, bcabc, bcabc, a, cbacb, cbacb. -/
def recipe22 {S : Type} (a b c : S) : List S :=
  [a, b, c, a, b, c, b, c, a, b, c, a, c, b, a, c, b, c, b, a, c, b]

/-- The recipe with 20 flips: ab, cabc, dbad, ba, cbac, dabd. -/
def recipe20 {S : Type} (a b c d : S) : List S :=
  [a, b, c, a, b, c, d, b, a, d, b, a, c, b, a, c, d, a, b, d]

/-- The triangle with sides 13, 14 and 15. -/
def triangle : Shape (Fin 3) Rat
  | 0 => (0, 0)
  | 1 => (14, 0)
  | 2 => (5, 12)

/-- Its three sides. -/
def side3 : Fin 3 → Side (Fin 3)
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 0)

end Flips
