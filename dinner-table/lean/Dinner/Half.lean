import Dinner.Basics
/-! At least half of the people get up; and what happens if it is only half of them. -/

namespace Dinner

/-! ## At least half -/

/-- Of two neighbouring chairs at least one changes its person. -/
theorem one_changes {n : Nat} {s s' : Nat → Nat} (h : ∀ p q, Neighbours n s p q → ¬ Neighbours n s' p q) :
    ∀ c < n, decide (s c ≠ s' c) = true ∨ decide (s ((c + 1) % n) ≠ s' ((c + 1) % n)) = true := fun c hc => by
  have h1 := h _ _ (right s hc)
  have h2 := right s' hc
  simp only [decide_eq_true_eq]
  refine Decidable.byContradiction fun h3 => ?_
  rw [not_or, Decidable.not_not, Decidable.not_not] at h3
  rw [← h3.1, ← h3.2] at h2
  exact h1 h2

theorem at_least_half_proof (n : Nat) (s s' : Nat → Nat) (h : ∀ p q, Neighbours n s p q → ¬ Neighbours n s' p q) :
    n ≤ 2 * gotUp n s s' := by
  have h1 := (cover n (one_changes h)).1
  rw [cnt_turn_one fun c => decide (s c ≠ s' c)] at h1
  rw [gotUp_eq]
  omega

/-! ## Only half: two camps -/

/-- If only half of the chairs change, it is every second one. -/
theorem every_second {n : Nat} {f : Nat → Bool} (h : ∀ c < n, f c = true ∨ f ((c + 1) % n) = true) (h2 : 2 * cnt f n ≤ n) :
    ∃ r, ∀ c < n, (f c = true ↔ c % 2 = r) := by
  have h3 := (cover (g := fun c => f ((c + 1) % n)) n h).2 (by rw [cnt_turn_one f]; omega)
  obtain ⟨r, hr, h0⟩ : ∃ r, r < 2 ∧ (f 0 = true ↔ 0 = r) := by
    cases f 0
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨0, by omega, by decide⟩
  refine ⟨r, fun c => ?_⟩
  induction c with
  | zero => exact fun _ => h0
  | succ c ih =>
    intro hc
    have h4 := ih (by omega)
    have h5 := h c (by omega)
    have h6 := h3 c (by omega)
    simp only [Nat.mod_eq_of_lt hc] at h5 h6
    have h7 : f (c + 1) = true ↔ ¬ f c = true := ⟨fun a b => h6 ⟨b, a⟩, fun a => h5.resolve_left a⟩
    rw [h7, h4]
    omega

/-- Nobody ever changes between the even and the odd chairs. -/
theorem camps {n k : Nat} {d : Nat → Nat → Nat} (hd : Dinner n k d) (half : ∀ t, t + 1 < k → 2 * gotUp n (d t) (d (t + 1)) ≤ n) :
    ∀ t < k, ∀ c < n, ∀ c' < n, d t c = d 0 c' → c % 2 = c' % 2 := by
  intro t
  induction t with
  | zero => intro ht c hc c' hc' e; rw [(hd.seating 0 ht).one c hc c' hc' e]
  | succ t ih =>
    intro ht c hc c' hc' e
    obtain ⟨r, hr⟩ := every_second (one_changes (hd.new t (t + 1) (by omega) ht)) (half t ht)
    simp only [decide_eq_true_eq] at hr
    by_cases h1 : d t c = d (t + 1) c
    · exact ih (by omega) c hc c' hc' (h1.trans e)
    · -- the person on chair c comes from a chair b that changes too
      obtain ⟨b, hb, h2⟩ := (hd.seating t (by omega)).chair ((hd.seating (t + 1) ht).person c hc)
      have h3 : d t b ≠ d (t + 1) b := fun h3 => by
        have h4 := (hd.seating (t + 1) ht).one b hb c hc (h3.symm.trans h2)
        subst h4
        exact h1 h3
      rw [(hr c hc).1 h1, ← (hr b hb).1 h3]
      exact ih (by omega) b hb c' hc' (h2.trans e)

theorem half_bound_proof (n k : Nat) (d : Nat → Nat → Nat) (hn : 3 ≤ n) (even : n % 2 = 0) (hd : Dinner n k d)
    (half : ∀ t, t + 1 < k → 2 * gotUp n (d t) (d (t + 1)) ≤ n) : k ≤ n / 4 := by
  by_cases hk : k = 0
  · omega
  have s0 := hd.seating 0 (by omega)
  obtain ⟨l, h1, h2, h3⟩ := hd.met hn (s0.person 0 (by omega)) k (Nat.le_refl k)
  have h4 := h2.length_le_of_subset (l₂ := (List.range (n / 2)).map fun j => d 0 (2 * j + 1)) fun q hq => by
    obtain ⟨t, ht, c, hc, h⟩ := h3 q hq
    have hs := hd.seating t ht
    have hc' := Nat.mod_lt (c + 1) (show 0 < n by omega)
    have h9 := next hc
    -- q sits on the chair b, next to the person d 0 0
    obtain ⟨a, b, ha, hb, h5, h6, h7⟩ : ∃ a b, a < n ∧ b < n ∧ d t a = d 0 0 ∧ d t b = q ∧ a % 2 ≠ b % 2 := by
      rcases h with h | h
      · exact ⟨c, _, hc, hc', h.1, h.2, by omega⟩
      · exact ⟨_, c, hc', hc, h.2, h.1, by omega⟩
    obtain ⟨x, hx, h8⟩ := s0.chair (hs.person b hb)
    have h10 := camps hd half t ht a ha 0 (by omega) h5
    have h11 := camps hd half t ht b hb x hx h8.symm
    refine List.mem_map.2 ⟨x / 2, List.mem_range.2 (by omega), ?_⟩
    rw [show 2 * (x / 2) + 1 = x by omega, h8, h6]
  rw [h1, List.length_map, List.length_range] at h4
  omega

/-! ## The rule: every second person goes four chairs on -/

/-- Who sits on chair c in course t. In the first course it is person c. -/
def four (n t c : Nat) : Nat := if c % 2 = 1 then c else if 4 * t ≤ c then c - 4 * t else c + n - 4 * t

theorem four_cases (n t c : Nat) : (c % 2 = 1 ∧ four n t c = c) ∨ (c % 2 = 0 ∧ 4 * t ≤ c ∧ four n t c = c - 4 * t) ∨
    (c % 2 = 0 ∧ c < 4 * t ∧ four n t c = c + n - 4 * t) := by
  unfold four; split
  · omega
  · split <;> omega

/-- An odd person a and an even person b are neighbours in course t only if b + 4t is a - 1 or a + 1, around the table. -/
def Meet (n t a b : Nat) : Prop :=
  a % 2 = 1 ∧ b % 2 = 0 ∧ (b + 4 * t + 1 = a ∨ b + 4 * t = a + 1 ∨ b + 4 * t + 1 = a + n ∨ b + 4 * t = a + 1 + n ∨ b + 4 * t + n = a + 1)

theorem four_meet {n t p q : Nat} (even : n % 2 = 0) (ht : t < n / 4) (h : Neighbours n (four n t) p q) : Meet n t p q ∨ Meet n t q p := by
  obtain ⟨c, hc, h⟩ := h
  have key : Meet n t (four n t c) (four n t ((c + 1) % n)) ∨ Meet n t (four n t ((c + 1) % n)) (four n t c) := by
    have a1 := four_cases n t c
    have a2 := four_cases n t ((c + 1) % n)
    unfold Meet
    rcases next hc with a5 | a5 <;> rw [a5.2] at a2 ⊢ <;> by_cases h2 : c % 2 = 1
    · left; refine ⟨by omega, by omega, ?_⟩; rcases a2 with a2 | a2 | a2 <;> omega
    · right; refine ⟨by omega, by omega, ?_⟩; rcases a1 with a1 | a1 | a1 <;> omega
    · left; refine ⟨by omega, by omega, ?_⟩; rcases a2 with a2 | a2 | a2 <;> omega
    · omega
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · exact key.symm

theorem four_dinner {n : Nat} (even : n % 2 = 0) : Dinner n (n / 4) (four n) := by
  refine ⟨fun t ht => ⟨fun c hc => ?_, fun c hc c' hc' e => ?_⟩, fun t u h1 h2 p q h3 h4 => ?_⟩
  · have := four_cases n t c; omega
  · rcases four_cases n t c with h | h | h <;> rcases four_cases n t c' with h' | h' | h' <;> omega
  · rcases four_meet even (by omega) h3 with ⟨a1, a2, h3⟩ | ⟨a1, a2, h3⟩ <;> rcases four_meet even h2 h4 with ⟨b1, b2, h4⟩ | ⟨b1, b2, h4⟩
    · rcases h3 with h3 | h3 | h3 | h3 | h3 <;> omega
    · omega
    · omega
    · rcases h3 with h3 | h3 | h3 | h3 | h3 <;> omega

theorem cnt_even (n : Nat) : cnt (fun c => decide (c % 2 = 0)) n = (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cnt_succ, ih]; simp only [decide_eq_true_eq]; split <;> omega

theorem half_reached_proof (n : Nat) (even : n % 2 = 0) :
    ∃ d, Dinner n (n / 4) d ∧ (∀ c, d 0 c = c) ∧ ∀ t, t + 1 < n / 4 →
      gotUp n (d t) (d (t + 1)) = n / 2 ∧
      (∀ c < n, c % 2 = 1 → d (t + 1) c = d t c) ∧ (∀ c < n, c % 2 = 0 → d (t + 1) ((c + 4) % n) = d t c) := by
  refine ⟨four n, four_dinner even, fun c => ?_, fun t ht => ⟨?_, fun c hc h => ?_, fun c hc h => ?_⟩⟩
  · have := four_cases n 0 c; omega
  · rw [gotUp_eq, cnt_congr (g := fun c => decide (c % 2 = 0)) fun c hc => ?_, cnt_even]
    · omega
    · have := four_cases n t c
      have := four_cases n (t + 1) c
      exact decide_eq_decide.2 (by omega)
  · have := four_cases n t c; have := four_cases n (t + 1) c; omega
  · have h1 := four_cases n t c
    have h2 := four_cases n (t + 1) ((c + 4) % n)
    have h3 := add_mod_lt hc (show 4 ≤ n by omega)
    split at h3 <;> rw [h3] at h2 ⊢ <;> rcases h1 with h1 | h1 | h1 <;> omega

end Dinner
