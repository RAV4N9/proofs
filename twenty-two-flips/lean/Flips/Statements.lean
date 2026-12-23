import Flips.Closing
import Flips.Counted
/-
What has been proved. The words used here are explained in Defs.lean.
-/
namespace Flips
open Lean.Grind

variable {I R : Type} [Field R]

/-- Any shape with straight sides, any three of its sides (each with two different ends):
the recipe of 22 flips puts every corner back where it was. -/
theorem home_after_22 (T : Shape I R) (a b c : Side I)
    (ha : dist2 (T a.1) (T a.2) ≠ 0) (hb : dist2 (T b.1) (T b.2) ≠ 0) (hc : dist2 (T c.1) (T c.2) ≠ 0) :
    run T (recipe22 a b c) = T := by
  rw [run_eq_act]
  · funext i; exact act_recipe22 T a b c ha hb hc _
  · intro s hs
    simp only [recipe22, List.mem_cons, List.not_mem_nil, or_false] at hs
    have : s = a ∨ s = b ∨ s = c := by grind
    rcases this with e | e | e <;> rw [e] <;> assumption

/-- Any shape with straight sides, any four of its sides: the recipe of 20 flips does it. -/
theorem home_after_20 (T : Shape I R) (a b c d : Side I)
    (ha : dist2 (T a.1) (T a.2) ≠ 0) (hb : dist2 (T b.1) (T b.2) ≠ 0)
    (hc : dist2 (T c.1) (T c.2) ≠ 0) (hd : dist2 (T d.1) (T d.2) ≠ 0) :
    run T (recipe20 a b c d) = T := by
  rw [run_eq_act]
  · funext i; exact act_recipe20 T a b c d ha hb hc hd _
  · intro s hs
    simp only [recipe20, List.mem_cons, List.not_mem_nil, or_false] at hs
    have : s = a ∨ s = b ∨ s = c ∨ s = d := by grind
    rcases this with e | e | e | e <;> rw [e] <;> assumption

/-- The recipes have 22 and 20 flips, and if the sides are different, no flip undoes the one before. -/
theorem recipes_fair {S : Type} (a b c d : S) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) :
    (recipe22 a b c).length = 22 ∧ NoUndo (recipe22 a b c) ∧
    (recipe20 a b c d).length = 20 ∧ NoUndo (recipe20 a b c d) := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;> simp only [recipe22, recipe20, NoUndo] <;> grind

/-- For the triangle with sides 13, 14 and 15, nothing shorter does it: at least one flip, fewer
than 22, never undoing the flip just made, and the triangle does not lie where it lay. -/
theorem none_shorter (w : List (Fin 3)) (some_flip : w ≠ []) (fair : NoUndo w) (short : w.length < 22) :
    run triangle (w.map side3) ≠ triangle := by
  intro h
  rw [run_eq_act] at h
  · have go_act : ∀ X, act triangle (w.map side3) X = go m3 w X := by
      intro X
      simp only [act, go, List.foldr_map, m3_mirror]
    have at0 := congrFun h 0
    have at1 := congrFun h 1
    have at2 := congrFun h 2
    simp only [go_act] at at0 at1 at2
    have inv : ∀ s X, (m3 s).on ((m3 s).on X) = X := by
      intro s X
      rw [← m3_mirror, ← m3_mirror]
      exact mirror_twice _ _ _ (by revert s; decide +kernel)
    exact none_home m3 inv (0, 0) (14, 0) (5, 12) (by decide +kernel) 10 clear3 w fair some_flip
      (by omega) at0 at1 at2
  · intro s hs
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
    have all : ∀ t : Fin 3, dist2 (triangle (side3 t).1) (triangle (side3 t).2) ≠ 0 := by decide +kernel
    exact all t

end Flips
