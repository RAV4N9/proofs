import Dinner.Statements
/-! Checks that the definitions say what they should. -/

namespace Dinner

/-! ## To decide by trying

`dinner_iff` proves that a dinner can be checked by looking at the chairs only. -/

instance (n : Nat) (s : Nat → Nat) (p q : Nat) : Decidable (Neighbours n s p q) := by unfold Neighbours; infer_instance

theorem seating_iff {n : Nat} {s : Nat → Nat} : Seating n s ↔ (∀ c < n, s c < n) ∧ ∀ c < n, ∀ c' < n, s c = s c' → c = c' :=
  ⟨fun h => ⟨h.person, h.one⟩, fun h => ⟨h.1, h.2⟩⟩

instance (n : Nat) (s : Nat → Nat) : Decidable (Seating n s) := decidable_of_iff _ seating_iff.symm

theorem dinner_iff {n k : Nat} {d : Nat → Nat → Nat} : Dinner n k d ↔
    (∀ t < k, Seating n (d t)) ∧ ∀ u < k, ∀ t < u, ∀ c < n, ¬ Neighbours n (d u) (d t c) (d t ((c + 1) % n)) := by
  refine ⟨fun h => ⟨h.seating, fun u hu t ht c hc => h.new t u ht hu _ _ (right _ hc)⟩, fun h => ⟨h.1, fun t u ht hu p q h1 h2 => ?_⟩⟩
  obtain ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h1
  · exact h.2 u hu t ht c hc h2
  · obtain ⟨c', hc', h3⟩ := h2
    exact h.2 u hu t ht c hc ⟨c', hc', h3.symm⟩

instance (n k : Nat) (d : Nat → Nat → Nat) : Decidable (Dinner n k d) := decidable_of_iff _ dinner_iff.symm

/-- The dinner with these rows: row t says who sits on the chairs 0, 1, 2, ... in course t. -/
def rows (l : List (List Nat)) (t c : Nat) : Nat := (l.getD t []).getD c c

/-! ## Seatings and neighbours -/

example : Seating 3 (rows [[2, 0, 1]] 0) := by decide
/-! Not a seating: person 1 on two chairs, and a person who was not invited. -/
example : ¬ Seating 3 (rows [[1, 0, 1]] 0) := by decide
example : ¬ Seating 3 (rows [[0, 1, 3]] 0) := by decide

/-! At a table with the people 3, 0, 4, 1, 2 the person 3 has the neighbours 0 and, around the end, 2. The order does not matter. -/
example : (List.range 5).filter (fun q => Neighbours 5 (rows [[3, 0, 4, 1, 2]] 0) 3 q) = [0, 2] := by decide
example : (List.range 5).filter (fun p => Neighbours 5 (rows [[3, 0, 4, 1, 2]] 0) p 3) = [0, 2] := by decide

/-! ## Dinners -/

/-! Two courses for five people. A third is not possible, whoever comes to sit where. -/
example : Dinner 5 2 (rows [[0, 1, 2, 3, 4], [0, 2, 4, 1, 3]]) := by decide
example (d : Nat → Nat → Nat) : ¬ Dinner 5 3 d := fun h => absurd (longest 5 3 d (by decide) h) (by decide)

/-! Not a dinner: all go one chair on (everybody keeps the neighbours); all sit the other way around; of six people
only 0 and 5 are side by side again, the first time over the end of the table; the first and the third course are the same; and in the second
course somebody is missing. -/
example : ¬ Dinner 5 2 (rows [[0, 1, 2, 3, 4], [4, 0, 1, 2, 3]]) := by decide
example : ¬ Dinner 5 2 (rows [[0, 1, 2, 3, 4], [4, 3, 2, 1, 0]]) := by decide
example : ¬ Dinner 6 2 (rows [[0, 1, 2, 3, 4, 5], [0, 5, 2, 4, 1, 3]]) := by decide
example : (List.range 6).map (fun p => (List.range 6).filter fun q => Neighbours 6 (rows [[0, 1, 2, 3, 4, 5]] 0) p q ∧
    Neighbours 6 (rows [[0, 5, 2, 4, 1, 3]] 0) p q) = [[5], [], [], [], [], [0]] := by decide
example : ¬ Dinner 5 3 (rows [[0, 1, 2, 3, 4], [0, 2, 4, 1, 3], [0, 1, 2, 3, 4]]) := by decide
example : ¬ Dinner 5 2 (rows [[0, 1, 2, 3, 4], [0, 2, 4, 1, 1]]) := by decide

/-! One course is always a dinner if everybody has a chair. -/
example (n : Nat) (s : Nat → Nat) (h : Seating n s) : Dinner n 1 fun _ => s := ⟨fun _ _ => h, fun t u h1 h2 => by omega⟩

/-! ## Who gets up -/

example : gotUp 5 (rows [[0, 1, 2, 3, 4]] 0) (rows [[0, 2, 4, 1, 3]] 0) = 4 := by decide
example : gotUp 5 (rows [[0, 1, 2, 3, 4]] 0) (rows [[0, 1, 2, 3, 4]] 0) = 0 := by decide

/-- The people who lose their chair. `gotUp_people` proves that there are always `gotUp n s s'` of them. -/
def people (n : Nat) (s s' : Nat → Nat) : List Nat := (List.range n).filter fun p => ∃ c < n, s c = p ∧ s' c ≠ p

example : people 5 (rows [[0, 1, 2, 3, 4]] 0) (rows [[0, 2, 4, 1, 3]] 0) = [1, 2, 3, 4] := by decide

/-! ## The rules -/

/-! Four chairs on, for eight people: 0, 2, 4 and 6 get up. Three courses are too many: 0 would come back to 7 and 1. -/
example : (List.range 2).map (fun t => (List.range 8).map (four 8 t)) = [[0, 1, 2, 3, 4, 5, 6, 7], [4, 1, 6, 3, 0, 5, 2, 7]] := by decide
example : Dinner 8 2 (four 8) ∧ ¬ Dinner 8 3 (rows [[0, 1, 2, 3, 4, 5, 6, 7], [4, 1, 6, 3, 0, 5, 2, 7], [0, 1, 2, 3, 4, 5, 6, 7]]) := by
  decide +kernel

/-! The host rule for eight people: the host is person 7 and goes from chair 0 to 6 and 4. The free chairs are 0, 2, 4, 6, 7, then
6, 0, 2, 4, 5. -/
example : (List.range 3).map (fun t => (List.range 8).map (walecki 8 t)) =
    [[7, 0, 1, 6, 2, 5, 3, 4], [2, 0, 3, 6, 4, 5, 7, 1], [4, 0, 5, 6, 7, 2, 3, 1]] := by decide
example : (List.range 5).map (freeChair 8 0) = [0, 2, 4, 6, 7] ∧ (List.range 5).map (freeChair 8 6) = [6, 0, 2, 4, 5] := by decide
example : Dinner 8 3 (walecki 8) ∧ ¬ Dinner 8 4 (walecki 8) := by decide +kernel
example : gotUp 8 (walecki 8 0) (walecki 8 1) = 5 ∧ gotUp 8 (walecki 8 1) (walecki 8 2) = 5 := by decide

/-! `BackByTwo` is more than a word: from the first to the third course the people do not go back by two free chairs. -/
example : ¬ BackByTwo 8 0 (walecki 8 0) (walecki 8 2) := fun h => absurd (h.back 0 (by decide)) (by decide)

/-! For seven people: three courses, five get up. -/
example : Dinner 7 3 (walecki 7) ∧ gotUp 7 (walecki 7 0) (walecki 7 1) = 5 ∧ gotUp 7 (walecki 7 1) (walecki 7 2) = 5 := by decide +kernel

/-! The second course for seven and for nine people, with four and five on their feet. -/
example : (List.range 7).map (odd 7) = [4, 1, 5, 3, 0, 2, 6] ∧ (List.range 9).map (odd 9) = [4, 1, 6, 3, 7, 5, 0, 2, 8] := by decide
example : Dinner 7 2 (rows [[0, 1, 2, 3, 4, 5, 6], [4, 1, 5, 3, 0, 2, 6]]) := by decide
example : gotUp 7 (rows [[0, 1, 2, 3, 4, 5, 6]] 0) (rows [[4, 1, 5, 3, 0, 2, 6]] 0) = 4 := by decide

end Dinner
