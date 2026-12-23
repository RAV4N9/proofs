import Dinner.Half
import Dinner.Host
/-! The least number of people who must get up for a second course. `Statements.lean` has the statements; `NAME_proof` in this and the other
files is the proof of `NAME` there. -/

namespace Dinner

theorem least_of_half {n g : Nat} (h : SecondCourse n g) (hg : 2 * g ≤ n + 1) : Least n g := by
  refine ⟨h, fun g' ⟨d, hd, e⟩ => ?_⟩
  have := at_least_half_proof n (d 0) (d 1) (hd.new 0 1 (by omega) (by omega))
  omega

/-! ## Five people -/

/-- On five chairs two people with one chair between them cannot both stay: nobody can come to this chair. -/
theorem five_stay {d : Nat → Nat → Nat} (hd : Dinner 5 2 d) {a : Nat} (ha : a < 5) (h1 : d 0 a = d 1 a)
    (h2 : d 0 ((a + 2) % 5) = d 1 ((a + 2) % 5)) : False := by
  have s0 := hd.seating 0 (by omega)
  have s1 := hd.seating 1 (by omega)
  have new := hd.new 0 1 (by omega) (by omega)
  have hb : (a + 1) % 5 < 5 := by omega
  -- the new neighbours of the person who comes to the chair a + 1
  have n1 := right (d 1) ha
  have n2 := left (d 1) hb
  rw [show ((a + 1) % 5 + 1) % 5 = (a + 2) % 5 by omega, ← h2] at n2
  rw [← h1] at n1
  -- this person sat on chair x before
  obtain ⟨x, hx, e⟩ := s0.chair (s1.person _ hb)
  rw [← e] at n1 n2
  have hx : x = a ∨ x = (a + 1) % 5 ∨ x = (a + 2) % 5 ∨ x = (a + 3) % 5 ∨ x = (a + 4) % 5 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have := s1.one _ ha _ hb (h1.symm.trans e); omega
  · exact new _ _ (right (d 0) ha) n1
  · have := s1.one _ (by omega) _ hb (h2.symm.trans e); omega
  · have h3 := right (d 0) (show (a + 2) % 5 < 5 by omega)
    rw [show ((a + 2) % 5 + 1) % 5 = (a + 3) % 5 by omega] at h3
    exact new _ _ h3 n2
  · have h3 := left (d 0) (show (a + 4) % 5 < 5 by omega)
    rw [show ((a + 4) % 5 + 1) % 5 = a by omega] at h3
    exact new _ _ h3 n1

/-- If of five chairs in a ring at most three change, and one of any two neighbours, then two stay that have one chair between them. -/
theorem five_ring : ∀ x0 x1 x2 x3 x4 : Bool, (x0 || x1) → (x1 || x2) → (x2 || x3) → (x3 || x4) → (x4 || x0) →
    ([x0, x1, x2, x3, x4].countP id) ≤ 3 →
    (x0 = false ∧ x2 = false) ∨ (x1 = false ∧ x3 = false) ∨ (x2 = false ∧ x4 = false) ∨ (x3 = false ∧ x0 = false) ∨
      (x4 = false ∧ x1 = false) := by decide

theorem five_four {d : Nat → Nat → Nat} (hd : Dinner 5 2 d) : 4 ≤ gotUp 5 (d 0) (d 1) := by
  refine Nat.lt_of_not_le fun h => ?_
  have h1 := one_changes (hd.new 0 1 (by omega) (by omega))
  have h2 := five_ring (decide (d 0 0 ≠ d 1 0)) (decide (d 0 1 ≠ d 1 1)) (decide (d 0 2 ≠ d 1 2)) (decide (d 0 3 ≠ d 1 3))
    (decide (d 0 4 ≠ d 1 4)) (by simpa using h1 0 (by omega)) (by simpa using h1 1 (by omega)) (by simpa using h1 2 (by omega))
    (by simpa using h1 3 (by omega)) (by simpa using h1 4 (by omega))
    (by simpa [gotUp, List.range, List.range.loop, List.countP_cons] using h)
  simp only [ne_eq, decide_not, Bool.not_eq_false', decide_eq_true_eq] at h2
  rcases h2 with h2 | h2 | h2 | h2 | h2
  · exact five_stay hd (a := 0) (by omega) h2.1 h2.2
  · exact five_stay hd (a := 1) (by omega) h2.1 h2.2
  · exact five_stay hd (a := 2) (by omega) h2.1 h2.2
  · exact five_stay hd (a := 3) (by omega) h2.1 h2.2
  · exact five_stay hd (a := 4) (by omega) h2.1 h2.2

/-! ## Seven people or more, an odd number -/

/-- Who sits on chair c in the second course, if in the first it was person c. -/
def odd (n c : Nat) : Nat :=
  if c = n - 5 then n - 2 else if c = n - 3 then 0 else if c = n - 2 then 2 else if c % 2 = 0 ∧ c + 7 ≤ n then c + 4 else c

theorem odd_cases {n c : Nat} (hn : 7 ≤ n) (ho : n % 2 = 1) (hc : c < n) : (c + 5 = n ∧ odd n c + 2 = n) ∨ (c + 3 = n ∧ odd n c = 0) ∨
    (c + 2 = n ∧ odd n c = 2) ∨ (c % 2 = 0 ∧ c + 7 ≤ n ∧ odd n c = c + 4) ∨ (c % 2 = 1 ∧ c + 4 ≤ n ∧ odd n c = c) ∨
    (c + 1 = n ∧ odd n c = c) := by
  unfold odd
  repeat' split
  all_goals omega

/-- Side by side in the first course. -/
def Side (n p q : Nat) : Prop := p + 1 = q ∨ q + 1 = p ∨ (p = 0 ∧ q + 1 = n) ∨ (q = 0 ∧ p + 1 = n)

theorem side_first {n p q : Nat} (h : Neighbours n (fun c => c) p q) : Side n p q := by
  obtain ⟨c, hc, h⟩ := h
  unfold Side
  rcases next hc with h1 | h1 <;> rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ <;> dsimp only at h0 h <;> omega

theorem odd_side {n c : Nat} (hn : 7 ≤ n) (ho : n % 2 = 1) (hc : c < n) : ¬ Side n (odd n c) (odd n ((c + 1) % n)) := by
  have h1 := odd_cases hn ho hc
  have h2 := odd_cases hn ho (Nat.mod_lt (c + 1) (show 0 < n by omega))
  unfold Side
  rcases next hc with h3 | h3 <;> rw [h3.2] at h2 ⊢ <;> rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;> omega

theorem cnt_odd {n : Nat} (hn : 7 ≤ n) (ho : n % 2 = 1) :
    ∀ j ≤ n, cnt (fun c => decide (c ≠ odd n c)) j = if j + 2 ≤ n then (j + 1) / 2 else (n + 1) / 2
  | 0, _ => by rw [cnt_zero]; split <;> omega
  | j + 1, hj => by
    rw [cnt_succ, cnt_odd hn ho j (by omega)]
    simp only [decide_eq_true_eq]
    rcases odd_cases hn ho (show j < n by omega) with h | h | h | h | h | h <;> repeat' split
    all_goals omega

theorem odd_second {n : Nat} (hn : 7 ≤ n) (ho : n % 2 = 1) : SecondCourse n ((n + 1) / 2) := by
  refine ⟨fun t => if t = 0 then fun c => c else odd n, ⟨fun t ht => ?_, fun t u h1 h2 p q h3 h4 => ?_⟩, ?_⟩
  · split
    · exact ⟨fun c hc => hc, fun c _ c' _ e => e⟩
    · refine ⟨fun c hc => ?_, fun c hc c' hc' e => ?_⟩
      · have := odd_cases hn ho hc; omega
      · rcases odd_cases hn ho hc with h | h | h | h | h | h <;> rcases odd_cases hn ho hc' with h' | h' | h' | h' | h' | h' <;> omega
  · rw [show t = 0 by omega, ite_eq_left rfl] at h3
    rw [show u = 1 by omega, ite_eq_right (by omega)] at h4
    have h3 := side_first h3
    obtain ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h4
    · exact odd_side hn ho hc h3
    · exact odd_side hn ho hc (by unfold Side at *; omega)
  · rw [gotUp_eq]
    refine (cnt_odd hn ho n (Nat.le_refl n)).trans (ite_eq_right (by omega))

/-! ## All together -/

theorem second_course_proof : (∀ g, ¬ SecondCourse 3 g) ∧ (∀ g, ¬ SecondCourse 4 g) ∧ Least 5 4 ∧ Least 6 4 ∧
    ∀ n, 7 ≤ n → Least n ((n + 1) / 2) := by
  refine ⟨fun g ⟨d, hd, _⟩ => ?_, fun g ⟨d, hd, _⟩ => ?_, ⟨?_, fun g ⟨d, hd, e⟩ => e ▸ five_four hd⟩, ⟨?_, fun g ⟨d, hd, e⟩ => ?_⟩,
    fun n hn => least_of_half ?_ (by omega)⟩
  · have := longest_proof 3 2 d (by omega) hd; omega
  · have := longest_proof 4 2 d (by omega) hd; omega
  · obtain ⟨d, hd, h⟩ := host_odd_proof 5 rfl
    exact ⟨d, hd, h 0 (by omega)⟩
  · obtain ⟨d, hd, h⟩ := host_even_proof 6 rfl
    exact ⟨d, hd, (h 0 (by omega)).1⟩
  · refine Nat.lt_of_not_le fun h => ?_
    have := half_bound_proof 6 2 d (by omega) rfl hd fun t ht => by
      have e' : gotUp 6 (d 0) (d (0 + 1)) = g := e
      rw [show t = 0 by omega]; omega
    omega
  · by_cases ho : n % 2 = 1
    · exact odd_second hn ho
    · obtain ⟨d, hd, _, h⟩ := half_reached_proof n (by omega)
      exact ⟨d, hd.first (by omega), by rw [(h 0 (by omega)).1]; omega⟩

end Dinner
