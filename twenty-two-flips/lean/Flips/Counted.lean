import Flips.Remainders
/- The count itself, for the triangle with sides 13, 14, 15. -/
namespace Flips
open Lean.Grind

/-- The three mirrors through the sides of the triangle, worked out. -/
def m3 : Fin 3 → Turn Rat
  | 0 => ⟨1, 0, 0, 0, by decide +kernel⟩
  | 1 => ⟨-7/25, -24/25, 448/25, 336/25, by decide +kernel⟩
  | 2 => ⟨-119/169, 120/169, 0, 0, by decide +kernel⟩

theorem m3_mirror (s : Fin 3) (X : Point Rat) :
    mirror (triangle (side3 s).1) (triangle (side3 s).2) X = (m3 s).on X := by
  match s with
  | 0 => simp only [mirror, dist2, triangle, side3, Turn.on, m3]; ext <;> grind
  | 1 => simp only [mirror, dist2, triangle, side3, Turn.on, m3]; ext <;> grind
  | 2 => simp only [mirror, dist2, triangle, side3, Turn.on, m3]; ext <;> grind

/-- The same mirrors in whole numbers with their remainders (made by programs/remainders.py, checked here). -/
def w3 : Fin 3 → Whole
  | 0 => ⟨1, 0, 0, 0, 1, 1, 1, 0, 2305843009213693950, 0, 0⟩
  | 1 => ⟨-7, -24, 448, 336, 25, 2213609288845146193, 645636042579834306, 2213609288845146192, 1660206966633859645, 184467440737095534, 1291272085159668626⟩
  | 2 => ⟨-119, 120, 0, 0, 169, 695846115206499358, 204660622119558634, 491185493086940724, 2101182387094135317, 0, 0⟩

theorem w3_fits (s : Fin 3) : (w3 s).fits (m3 s) := by revert s; decide +kernel

/-- A place with whole-number coordinates stands for itself. -/
theorem stands_whole (a b : Nat) : Stands ((a : Int), (b : Int)) (a, b) :=
  ⟨1, 1, a, b, by simp, by simp, by simp, by simp, by simp⟩

theorem count3 : check (listed w3) 10 [⟨0, (0, 0), (14, 0)⟩] = true := by decide +kernel

theorem clear3 (i : Nat) (h : i ≤ 10) : Clear m3 (0, 0) (14, 0) i :=
  clear_of_check w3 m3 w3_fits _ _ (0, 0) (14, 0) (stands_whole 0 0) (stands_whole 14 0) (by decide) (by decide) 10 count3 i h

end Flips
