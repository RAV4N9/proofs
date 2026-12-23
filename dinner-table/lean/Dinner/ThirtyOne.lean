import Dinner.Statements
/-!
# Thirty-one people

At an odd table at least (n + 1) / 2 people get up. For small odd tables this number is too small for the longest dinner. For 31 people it
is enough: 16 get up each time, and there are 15 courses, the most there can be.
-/

namespace Dinner

/-- The first course. The people are 0, ..., 14 (red), 15, ..., 29 (blue) and 30 (the guest). -/
def first31 : List Nat :=
  [22, 3, 0, 5, 15, 23, 9, 11, 27, 1, 19, 13, 4, 28, 6, 7, 24, 25, 12, 17, 2, 10, 14, 30, 29, 16, 8, 20, 26, 21, 18]

/-- The next person of the same colour, after the last the first again; the guest stays the guest. -/
def next31 (t p : Nat) : Nat := if p < 15 then (p + t) % 15 else if p < 30 then 15 + (p - 15 + t) % 15 else p

/-- Course t: go 20 t chairs on in the first course, and take from the person there the t-th next one. -/
def dinner31 (t c : Nat) : Nat := next31 t (first31.getD ((c + 20 * t) % 31) 0)

/-- In which course the red person 0 sits next to the person y of the same colour or of the other one, and the blue person 0 likewise. The
entries for a person and themself are never used. -/
def meets : List (List Nat) :=
  [[0, 9, 6, 0, 5, 0, 2, 5, 13, 11, 10, 1, 12, 4, 8],
   [13, 4, 8, 14, 12, 3, 2, 9, 7, 11, 10, 14, 7, 3, 6],
   [13, 7, 5, 10, 3, 0, 2, 14, 2, 11, 13, 8, 11, 6, 3],
   [0, 6, 1, 12, 12, 9, 10, 7, 0, 4, 4, 8, 9, 14, 5]]

/-- In which course p and q are neighbours. The others follow from `meets`: if both people go one number on, they meet one course later. -/
def course31 (p q : Nat) : Nat :=
  if p = 30 then (q % 15 + [1, 1].getD (q / 15) 0) % 15
  else if q = 30 then (p % 15 + [1, 1].getD (p / 15) 0) % 15
  else ((meets.getD (2 * (p / 15) + q / 15) []).getD ((q % 15 + 15 - p % 15) % 15) 0 + p % 15) % 15

theorem course31_right : ∀ t < 15, ∀ c < 31,
    course31 (dinner31 t c) (dinner31 t ((c + 1) % 31)) = t ∧ course31 (dinner31 t ((c + 1) % 31)) (dinner31 t c) = t := by
  decide +kernel

theorem course31_neighbours {t p q : Nat} (ht : t < 15) (h : Neighbours 31 (dinner31 t) p q) : course31 p q = t := by
  obtain ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact (course31_right t ht c hc).1
  · exact (course31_right t ht c hc).2

/-- The chair of person p in course t. -/
def chair31 (t p : Nat) : Nat := (first31.idxOf (next31 (15 - t) p) + 31 * t - 20 * t) % 31

theorem chair31_right : ∀ t < 15, ∀ c < 31, dinner31 t c < 31 ∧ chair31 t (dinner31 t c) = c := by decide +kernel

theorem dinner31_right : Dinner 31 15 dinner31 where
  seating t ht := ⟨fun c hc => (chair31_right t ht c hc).1, fun c hc c' hc' h => by
    rw [← (chair31_right t ht c hc).2, ← (chair31_right t ht c' hc').2, h]⟩
  new t u htu hu p q h1 h2 := by
    have h3 := course31_neighbours (by omega) h1
    have h4 := course31_neighbours hu h2
    omega

/-- With 31 people there is a dinner of 15 courses in which 16 people get up each time. -/
theorem thirty_one : ∃ d, Dinner 31 15 d ∧ ∀ t, t + 1 < 15 → gotUp 31 (d t) (d (t + 1)) = 16 :=
  ⟨dinner31, dinner31_right, fun t ht => (by decide +kernel : ∀ t < 14, gotUp 31 (dinner31 t) (dinner31 (t + 1)) = 16) t (by omega)⟩

/-- 15 courses are the most for 31 people, whoever gets up. -/
theorem thirty_one_longest (k : Nat) (d : Nat → Nat → Nat) (dinner : Dinner 31 k d) : k ≤ 15 := by
  have := longest 31 k d (by decide) dinner
  omega

/-- 16 are the fewest who can get up between two courses. -/
theorem thirty_one_fewest (s s' : Nat → Nat) (new : ∀ p q, Neighbours 31 s p q → ¬ Neighbours 31 s' p q) : 16 ≤ gotUp 31 s s' := by
  have := at_least_half 31 s s' new
  omega

end Dinner
