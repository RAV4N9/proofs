import Dinner.Basics
/-! The seatings of Walecki, put on the chairs so that few people move. -/

namespace Dinner

/-- Who sits on the chair number r from the host in course k. The host is the person n - 1. On chair 2j + 1 sits the person k - j, on chair 2j
the person k + j, and the numbers go around the clock with n - 1 hours. (For the courses that we use, k + j does not go past the end.) -/
def fromHost (n k r : Nat) : Nat :=
  if r = 0 then n - 1 else if r % 2 = 0 then k + r / 2 else if r / 2 ≤ k then k - r / 2 else k + (n - 1) - r / 2

/-- Who sits on chair c in course k. The host sits on chair -2k. -/
def walecki (n k c : Nat) : Nat := fromHost n k ((c + 2 * k) % n)

theorem fromHost_cases (n k r : Nat) : (r = 0 ∧ fromHost n k r = n - 1) ∨ (0 < r ∧ r % 2 = 0 ∧ fromHost n k r = k + r / 2) ∨
    (r % 2 = 1 ∧ r / 2 ≤ k ∧ fromHost n k r = k - r / 2) ∨ (r % 2 = 1 ∧ k < r / 2 ∧ fromHost n k r = k + (n - 1) - r / 2) := by
  unfold fromHost
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- The host has the neighbours k and k + n / 2; the numbers of two other neighbours add up to 2k or 2k + 1, around the clock. -/
def Sums (n k p q : Nat) : Prop :=
  (p = n - 1 ∧ (q = k ∨ q = k + n / 2)) ∨ (q = n - 1 ∧ (p = k ∨ p = k + n / 2)) ∨
  (p < n - 1 ∧ q < n - 1 ∧ (p + q = 2 * k ∨ p + q = 2 * k + 1 ∨ p + q = 2 * k + (n - 1) ∨ p + q = 2 * k + 1 + (n - 1)))

theorem sums_next {n k r : Nat} (hk : k < (n - 1) / 2) (hr : r < n) : Sums n k (fromHost n k r) (fromHost n k ((r + 1) % n)) := by
  have h1 := fromHost_cases n k r
  have h2 := fromHost_cases n k ((r + 1) % n)
  rcases next hr with h3 | h3 <;> rw [h3.2] at h2 ⊢
  · by_cases h0 : r = 0
    · refine .inl ⟨by omega, .inl ?_⟩
      subst h0
      omega
    · refine .inr (.inr ?_)
      rcases h1 with h1 | h1 | h1 | h1
      · omega
      · rcases h2 with h2 | h2 | h2 | h2
        · omega
        · omega
        · exact ⟨by omega, by omega, .inl (by omega)⟩
        · exact ⟨by omega, by omega, .inr (.inr (.inl (by omega)))⟩
      · rcases h2 with h2 | h2 | h2 | h2
        · omega
        · exact ⟨by omega, by omega, .inr (.inl (by omega))⟩
        · omega
        · omega
      · rcases h2 with h2 | h2 | h2 | h2
        · omega
        · exact ⟨by omega, by omega, .inr (.inr (.inr (by omega)))⟩
        · omega
        · omega
  · refine .inr (.inl ⟨by omega, .inr ?_⟩)
    rcases h1 with h1 | h1 | h1 | h1 <;> omega

theorem sums {n k p q : Nat} (hk : k < (n - 1) / 2) (h : Neighbours n (walecki n k) p q) : Sums n k p q ∨ Sums n k q p := by
  obtain ⟨c, hc, h⟩ := h
  have h1 := sums_next hk (Nat.mod_lt (c + 2 * k) (show 0 < n by omega))
  have e : ((c + 1) % n + 2 * k) % n = ((c + 2 * k) % n + 1) % n := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  simp only [walecki, e] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl h1
  · exact .inr h1

theorem sums_new {n t u p q : Nat} (h1 : t < u) (h2 : u < (n - 1) / 2) (h3 : Sums n t p q) (h4 : Sums n u p q ∨ Sums n u q p) : False := by
  unfold Sums at h3 h4
  rcases h3 with ⟨a, h3⟩ | ⟨a, h3⟩ | ⟨a, a', h3⟩
  · rcases h4 with (⟨b, h4⟩ | ⟨b, h4⟩ | ⟨b, b', h4⟩) | (⟨b, h4⟩ | ⟨b, h4⟩ | ⟨b, b', h4⟩) <;> omega
  · rcases h4 with (⟨b, h4⟩ | ⟨b, h4⟩ | ⟨b, b', h4⟩) | (⟨b, h4⟩ | ⟨b, h4⟩ | ⟨b, b', h4⟩) <;> omega
  · rcases h4 with (⟨b, h4⟩ | ⟨b, h4⟩ | ⟨b, b', h4⟩) | (⟨b, h4⟩ | ⟨b, h4⟩ | ⟨b, b', h4⟩) <;>
      first | (clear h3 h4; omega) | (rcases h3 with h3 | h3 | h3 | h3 <;> omega)

theorem walecki_dinner (n : Nat) : Dinner n ((n - 1) / 2) (walecki n) := by
  refine ⟨fun k hk => ⟨fun c hc => ?_, fun c hc c' hc' e => ?_⟩, fun t u h1 h2 p q h3 h4 => ?_⟩
  · have h1 := Nat.mod_lt (c + 2 * k) (show 0 < n by omega)
    have h2 := fromHost_cases n k ((c + 2 * k) % n)
    rw [walecki]
    omega
  · have h1 := Nat.mod_lt (c + 2 * k) (show 0 < n by omega)
    have h2 := fromHost_cases n k ((c + 2 * k) % n)
    have h3 := Nat.mod_lt (c' + 2 * k) (show 0 < n by omega)
    have h4 := fromHost_cases n k ((c' + 2 * k) % n)
    rw [walecki, walecki] at e
    have h5 : (c + 2 * k) % n = (c' + 2 * k) % n := by
      rcases h2 with h2 | h2 | h2 | h2 <;> rcases h4 with h4 | h4 | h4 | h4 <;> omega
    rw [add_mod_lt hc (by omega), add_mod_lt hc' (by omega)] at h5
    split at h5 <;> split at h5 <;> omega
  · have h5 := sums h2 h4
    rcases sums (by omega) h3 with h6 | h6
    · exact sums_new h1 h2 h6 h5
    · exact sums_new h1 h2 h6 h5.symm

/-! ## Who gets up -/

/-- We count from the place of the host in course k. The chairs 1, 3, ... keep their person, but for the last one or two chairs. -/
theorem keeps {n k r : Nat} (hk : k + 1 < (n - 1) / 2) (hr : r < n) :
    fromHost n (k + 1) ((r + 2) % n) = fromHost n k r ↔ r % 2 = 1 ∧ r + 3 ≤ 2 * (n / 2) := by
  have h1 := fromHost_cases n k r
  have h2 := fromHost_cases n (k + 1) ((r + 2) % n)
  have h3 := add_mod_lt hr (show 2 ≤ n by omega)
  split at h3 <;> rw [h3] at h2 ⊢ <;> rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega

theorem walecki_next (n k c : Nat) : walecki n (k + 1) c = fromHost n (k + 1) (((c + 2 * k) % n + 2) % n) := by
  rw [walecki, Nat.mod_add_mod]; congr 2

theorem cnt_keeps (m : Nat) : ∀ j, cnt (fun r => decide (¬ (r % 2 = 1 ∧ r + 3 ≤ 2 * m))) j = j - min (j / 2) (m - 1)
  | 0 => by simp [cnt_zero]
  | j + 1 => by rw [cnt_succ, cnt_keeps m j]; simp only [decide_eq_true_eq]; split <;> omega

theorem walecki_gotUp {n k : Nat} (hk : k + 1 < (n - 1) / 2) : gotUp n (walecki n k) (walecki n (k + 1)) = n - (n / 2 - 1) := by
  rw [gotUp_eq, cnt_congr (g := fun c => (fun r => decide (¬ (r % 2 = 1 ∧ r + 3 ≤ 2 * (n / 2)))) ((c + 2 * k) % n)) fun c hc => ?_,
    cnt_turn (fun r => decide (¬ (r % 2 = 1 ∧ r + 3 ≤ 2 * (n / 2)))) n (2 * k), cnt_keeps]
  · omega
  · have h1 := keeps hk (Nat.mod_lt (c + 2 * k) (show 0 < n by omega))
    rw [walecki_next, walecki]
    exact decide_eq_decide.2 (not_congr (eq_comm.trans h1))

theorem host_odd_proof (n : Nat) (odd : n % 2 = 1) :
    ∃ d, Dinner n ((n - 1) / 2) d ∧ ∀ t, t + 1 < (n - 1) / 2 → gotUp n (d t) (d (t + 1)) = (n + 3) / 2 :=
  ⟨walecki n, walecki_dinner n, fun t ht => by rw [walecki_gotUp ht]; omega⟩

/-! ## The rule to say aloud, for even n -/

/-- Counted from the host the free chairs are 0, 2, 4, ..., n - 2, n - 1. -/
theorem back {n k i : Nat} (even : n % 2 = 0) (hk : k + 1 < (n - 1) / 2) (hi : i < n / 2 + 1) :
    fromHost n (k + 1) ((min (2 * i) (n - 1) + 2) % n) = fromHost n k (min (2 * ((i + 2) % (n / 2 + 1))) (n - 1)) := by
  have h1 := add_mod_lt hi (show 2 ≤ n / 2 + 1 by omega)
  have h2 := add_mod_lt (show min (2 * i) (n - 1) < n by omega) (show 2 ≤ n by omega)
  -- the free chairs number a and b are the same chair, from the new place of the host and from the old one
  have done : ∀ a b, (min (2 * i) (n - 1) + 2) % n = a → min (2 * ((i + 2) % (n / 2 + 1))) (n - 1) = b →
      fromHost n (k + 1) a = fromHost n k b →
      fromHost n (k + 1) ((min (2 * i) (n - 1) + 2) % n) = fromHost n k (min (2 * ((i + 2) % (n / 2 + 1))) (n - 1)) := by
    intro a b ha hb h; rw [ha, hb, h]
  by_cases c1 : i + 2 < n / 2
  · rw [ite_eq_left (by omega)] at h1 h2
    refine done (2 * i + 2) (2 * i + 4) (by omega) (by omega) ?_
    rw [fromHost, fromHost, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  by_cases c2 : i + 2 = n / 2
  · rw [ite_eq_left (by omega)] at h1 h2
    refine done (n - 2) (n - 1) (by omega) (by omega) ?_
    rw [fromHost, fromHost, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega
  rw [ite_eq_right (by omega)] at h1 h2
  by_cases c3 : i + 1 = n / 2
  · refine done 0 0 (by omega) (by omega) ?_
    rw [fromHost, fromHost, ite_eq_left rfl, ite_eq_left rfl]
  · refine done 1 2 (by omega) (by omega) ?_
    rw [fromHost, fromHost, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    omega

theorem host_even_proof (n : Nat) (even : n % 2 = 0) :
    ∃ d, Dinner n ((n - 2) / 2) d ∧ ∀ t, t + 1 < (n - 2) / 2 →
      gotUp n (d t) (d (t + 1)) = n / 2 + 1 ∧ ∃ h < n, d t h = n - 1 ∧ BackByTwo n h (d t) (d (t + 1)) := by
  refine ⟨walecki n, (walecki_dinner n).first (by omega), fun t ht => ⟨by rw [walecki_gotUp (by omega)]; omega, ?_⟩⟩
  -- the host sits on chair h
  obtain ⟨h, hh, e⟩ : ∃ h < n, h + 2 * t = n ∨ h + 2 * t = 0 := by
    by_cases h0 : t = 0
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨n - 2 * t, by omega, by omega⟩
  -- the chair number r from the host
  have place : ∀ r < n, ((h + r) % n + 2 * t) % n = r := fun r hr => by
    rw [Nat.mod_add_mod]
    rcases e with e | e
    · rw [show h + r + 2 * t = r + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · rw [show h + r + 2 * t = r by omega, Nat.mod_eq_of_lt hr]
  refine ⟨h, hh, ?_, fun i hi => ?_, fun c hc hf => ?_⟩
  · have h1 := place 0 (by omega)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hh] at h1
    rw [walecki, h1, fromHost, ite_eq_left rfl]
  · rw [walecki_next, walecki, freeChair, freeChair, place _ (by omega), place _ (by omega)]
    exact back even (by omega) hi
  · have hr := Nat.mod_lt (c + 2 * t) (show 0 < n by omega)
    rw [walecki_next, walecki]
    refine (keeps (by omega) hr).2 ?_
    -- otherwise c is a free chair
    have free : ∀ i < n / 2 + 1, (c + 2 * t) % n ≠ min (2 * i) (n - 1) := fun i hi h1 => by
      refine hf i hi ?_
      rw [freeChair, ← h1, Nat.add_mod_mod]
      rcases e with e | e
      · rw [show h + (c + 2 * t) = c + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      · rw [show h + (c + 2 * t) = c by omega, Nat.mod_eq_of_lt hc]
    have h1 := free ((c + 2 * t) % n / 2) (by omega)
    have h2 := free (n / 2) (by omega)
    omega

end Dinner
