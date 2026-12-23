import Cloth.Defs
/-! `HangsTogether` is strong connectivity of the orientation "a lies over b", and `s` does not depend on how
the cloths are listed. -/
namespace Cloth

theorem hangsTogether_iff_stronglyConnected {m n : Nat} (c : Cloth m n) :
    HangsTogether c ↔ ∀ a b, Reaches c a b := by
  constructor
  · intro h a b
    apply Classical.byContradiction
    intro hab
    refine h ⟨fun x => ¬ Reaches c a x, ⟨b, hab⟩, ⟨a, fun h => h (.refl a)⟩, ?_⟩
    intro x y hx hy hxy
    have hy := Classical.not_not.mp hy
    have key : ¬ Over c y x := fun h => hx (.step hy h)
    cases x <;> cases y <;> simp_all [Cross, Over]
  · rintro h ⟨S, ⟨b, hb⟩, ⟨a, ha⟩, top⟩
    have key : ∀ x, Reaches c a x → ¬ S x := by
      intro x hx
      induction hx with
      | refl => exact ha
      | @step y z _ hyz ih =>
        intro hz
        have := top z y hz ih
        cases z <;> cases y <;> simp_all [Cross, Over]
    exact key b (h a b) hb

/-- Any list that holds each cloth that hangs together exactly once has length `s m n`. -/
theorem s_eq_length {m n : Nat} (L : List (Cloth m n)) (hL : L.Nodup)
    (h : ∀ c, c ∈ L ↔ HangsTogether c) : s m n = L.length := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup ((nodup_allCloths m n).filter _) hL]
  intro c
  simp [h, mem_allCloths]

end Cloth
