import Reverse.Longest
/-! The longest walk with leading zeros dropped: the theorem, about the definitions in `Reverse/LongestDefs.lean`. -/
namespace ReverseAddOne

/-- A walk meets the cycle for the first time at one time only. -/
theorem enters_unique (b x s t : Nat) (h : Enters b x s) (k : Enters b x t) : s = t := enters_unique' h k

/-- In any base `b ≥ 2`, for any `n ≥ 1`: from every `x` with `1 ≤ x ≤ b ^ n` the walk meets the cycle after at
most `longest b n` steps; from `start b n`, a number with `n` digits, after exactly so many; and from every smaller
number after fewer. -/
theorem longest_walk (b n : Nat) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (∀ x, 1 ≤ x → x ≤ b ^ n → ∃ t, t ≤ longest b n ∧ Enters b x t) ∧
    (b ^ (n - 1) ≤ start b n ∧ start b n < b ^ n ∧ Enters b (start b n) (longest b n)) ∧
    (∀ x, 1 ≤ x → x < start b n → ∃ t, t < longest b n ∧ Enters b x t) := by
  refine ⟨fun x h1 h2 => enters_of_within (upper b hb n hn x h1 h2), ?_, ?_⟩
  · by_cases h : n = 1
    · subst h
      refine ⟨by simp [start], by simp [start]; omega, ?_⟩
      have e : start b 1 = 1 := by simp [start]
      rw [e, longest_one]
      refine Enters.prev (y := 2) (fun h => by have := h.1; omega) (revAdd_small b 1 hb (by omega) (by omega)) ⟨⟨Nat.le_refl 2, hb⟩, fun s hs => by omega⟩
    · have e : start b n = b ^ (n - 1) + 1 := by simp [start, h]
      rw [e]
      refine ⟨by omega, ?_, attained b hb n (by omega)⟩
      have h1 : 2 ≤ b ^ (n - 1) := Nat.le_trans hb (by
        have := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n - 1 by omega); rw [Nat.pow_one] at this; exact this)
      have h2 : b ^ n = b ^ (n - 1) * b := by rw [← Nat.pow_succ]; congr 1; omega
      have h3 := Nat.mul_le_mul_left (b ^ (n - 1)) hb
      omega
  · intro x h1 h2
    by_cases h : n = 1
    · subst h; simp [start] at h2; omega
    · have e : start b n = b ^ (n - 1) + 1 := by simp [start, h]
      obtain ⟨t, ht, hE⟩ := enters_of_within (upper b hb (n - 1) (by omega) x h1 (by omega))
      have := longest_lt b hb (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at this
      exact ⟨t, by omega, hE⟩

end ReverseAddOne
