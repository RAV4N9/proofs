import Dinner.Defs
/-! First facts: chairs around the table, counting, and seatings. -/

namespace Dinner

/-! ## Around the table -/

theorem add_mod_lt {n x a : Nat} (hx : x < n) (ha : a ≤ n) : (x + a) % n = if x + a < n then x + a else x + a - n := by
  split
  · next h => exact Nat.mod_eq_of_lt h
  · next h => rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem next {n c : Nat} (hc : c < n) : (c + 1 < n ∧ (c + 1) % n = c + 1) ∨ (c + 1 = n ∧ (c + 1) % n = 0) := by
  have := add_mod_lt hc (show 1 ≤ n by omega)
  split at this <;> omega

/-! ## Counting -/

/-- How many of the numbers below n have the property f. -/
def cnt (f : Nat → Bool) (n : Nat) : Nat := (List.range n).countP f

theorem gotUp_eq (n : Nat) (s s' : Nat → Nat) : gotUp n s s' = cnt (fun c => decide (s c ≠ s' c)) n := rfl

theorem cnt_zero (f : Nat → Bool) : cnt f 0 = 0 := rfl

theorem cnt_succ (f : Nat → Bool) (n : Nat) : cnt f (n + 1) = cnt f n + if f n then 1 else 0 := by
  rw [cnt, List.range_succ, List.countP_append, List.countP_singleton, cnt]

theorem cnt_congr {f g : Nat → Bool} : ∀ {n : Nat}, (∀ c < n, f c = g c) → cnt f n = cnt g n
  | 0, _ => rfl
  | n + 1, h => by rw [cnt_succ, cnt_succ, cnt_congr fun c hc => h c (by omega), h n (by omega)]

theorem cnt_first (f : Nat → Bool) : ∀ n, cnt f (n + 1) = cnt (fun c => f (c + 1)) n + if f 0 then 1 else 0
  | 0 => by rw [cnt_succ, cnt_zero, cnt_zero]
  | n + 1 => by rw [cnt_succ, cnt_first f n, cnt_succ _ n]; omega

/-- It does not matter from which chair we start to count. -/
theorem cnt_turn_one (f : Nat → Bool) : ∀ n, cnt (fun c => f ((c + 1) % n)) n = cnt f n
  | 0 => rfl
  | n + 1 => by
    rw [cnt_succ, cnt_first, Nat.mod_self]
    exact congrArg (· + _) (cnt_congr fun c hc => by rw [Nat.mod_eq_of_lt (by omega)])

theorem cnt_turn (f : Nat → Bool) (n : Nat) : ∀ a, cnt (fun c => f ((c + a) % n)) n = cnt f n
  | 0 => cnt_congr fun c hc => by rw [Nat.add_zero, Nat.mod_eq_of_lt hc]
  | a + 1 => by
    rw [← cnt_turn f n a, ← cnt_turn_one (fun c => f ((c + a) % n)) n]
    exact cnt_congr fun c _ => by rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 a]

/-- If every number below n has one of two properties, they count at least n together. If they count no more, no number has both. -/
theorem cover {f g : Nat → Bool} : ∀ n, (∀ c < n, f c = true ∨ g c = true) →
    n ≤ cnt f n + cnt g n ∧ (cnt f n + cnt g n ≤ n → ∀ c < n, ¬ (f c = true ∧ g c = true))
  | 0, _ => ⟨by omega, fun _ c hc => by omega⟩
  | n + 1, h => by
    have h1 := cover n fun c hc => h c (by omega)
    have h2 := h n (by omega)
    rw [cnt_succ, cnt_succ]
    refine ⟨by grind, fun h3 c hc h4 => ?_⟩
    by_cases h5 : c = n
    · subst h5; rw [ite_eq_left h4.1, ite_eq_left h4.2] at h3; omega
    · exact h1.2 (by grind) c (by omega) h4

/-! ## Seatings and dinners -/

/-- Everybody sits somewhere. -/
theorem Seating.chair {n : Nat} {s : Nat → Nat} (hs : Seating n s) {p : Nat} (hp : p < n) : ∃ c < n, s c = p := by
  refine Classical.byContradiction fun h => ?_
  have h1 : (p :: (List.range n).map s).Nodup := by
    refine List.nodup_cons.2 ⟨fun h2 => ?_, List.pairwise_map.2 ?_⟩
    · obtain ⟨c, hc, e⟩ := List.mem_map.1 h2
      exact h ⟨c, List.mem_range.1 hc, e⟩
    · exact List.nodup_range.imp_of_mem fun {a b} ha hb hab e => hab (hs.one a (List.mem_range.1 ha) b (List.mem_range.1 hb) e)
  have h2 := h1.length_le_of_subset (l₂ := List.range n) fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_range.2 hp
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (hs.person c (List.mem_range.1 hc))
  simp at h2
  omega

/-- As many people get up as chairs change: `gotUp` is the number of people p whose chair c has somebody else in the next course. -/
theorem gotUp_people {n : Nat} {s s' : Nat → Nat} (hs : Seating n s) :
    (List.range n).countP (fun p => ∃ c < n, s c = p ∧ s' c ≠ p) = gotUp n s s' := by
  rw [gotUp, List.countP_eq_length_filter, List.countP_eq_length_filter]
  refine Eq.trans ?_ (List.length_map (f := s))
  refine Nat.le_antisymm (List.Nodup.length_le_of_subset (List.nodup_range.filter _) fun p hp => ?_)
    (List.Nodup.length_le_of_subset (List.pairwise_map.2 ?_) fun p hp => ?_)
  · obtain ⟨c, hc, h1, h2⟩ := of_decide_eq_true (List.mem_filter.1 hp).2
    exact List.mem_map.2 ⟨c, List.mem_filter.2 ⟨List.mem_range.2 hc, decide_eq_true fun h => h2 (h.symm.trans h1)⟩, h1⟩
  · refine (List.nodup_range.filter _).imp_of_mem fun {a b} ha hb hab e => hab ?_
    exact hs.one a (List.mem_range.1 (List.mem_filter.1 ha).1) b (List.mem_range.1 (List.mem_filter.1 hb).1) e
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
    have h1 := List.mem_range.1 h1
    exact List.mem_filter.2 ⟨List.mem_range.2 (hs.person c h1), decide_eq_true ⟨c, h1, rfl, fun h => of_decide_eq_true h2 h.symm⟩⟩

theorem right {n c : Nat} (s : Nat → Nat) (hc : c < n) : Neighbours n s (s c) (s ((c + 1) % n)) := ⟨c, hc, .inl ⟨rfl, rfl⟩⟩

theorem left {n c : Nat} (s : Nat → Nat) (hc : c < n) : Neighbours n s (s ((c + 1) % n)) (s c) := ⟨c, hc, .inr ⟨rfl, rfl⟩⟩

/-- The first courses of a dinner are a dinner. -/
theorem Dinner.first {n k j : Nat} {d : Nat → Nat → Nat} (hd : Dinner n k d) (h : j ≤ k) : Dinner n j d :=
  ⟨fun t ht => hd.seating t (by omega), fun t u h1 h2 => hd.new t u h1 (by omega)⟩

/-- In k courses everybody has 2k different neighbours. -/
theorem Dinner.met {n k : Nat} {d : Nat → Nat → Nat} (hn : 3 ≤ n) (hd : Dinner n k d) {p : Nat} (hp : p < n) :
    ∀ j ≤ k, ∃ l : List Nat, l.length = 2 * j ∧ l.Nodup ∧ ∀ q ∈ l, ∃ t < j, Neighbours n (d t) p q
  | 0, _ => ⟨[], rfl, List.nodup_nil, fun q hq => by simp at hq⟩
  | j + 1, hj => by
    obtain ⟨l, h1, h2, h3⟩ := hd.met hn hp j (by omega)
    obtain ⟨c, hc, rfl⟩ := (hd.seating j (by omega)).chair hp
    have hs := hd.seating j (by omega)
    -- b is the chair before c
    obtain ⟨b, hb, e⟩ : ∃ b < n, (b + 1) % n = c := by
      by_cases h : c = 0
      · exact ⟨n - 1, by omega, by rw [show n - 1 + 1 = n by omega, Nat.mod_self, h]⟩
      · exact ⟨c - 1, by omega, by rw [show c - 1 + 1 = c by omega, Nat.mod_eq_of_lt hc]⟩
    have r1 := right (d j) hc
    have r2 : Neighbours n (d j) (d j c) (d j b) := by have := left (d j) hb; rwa [e] at this
    have old : ∀ q ∈ l, ¬ Neighbours n (d j) (d j c) q := fun q hq => by
      obtain ⟨t, ht, h4⟩ := h3 q hq
      exact hd.new t j ht (by omega) _ _ h4
    have ne : d j b ≠ d j ((c + 1) % n) := fun h => by
      have h5 := hs.one b hb _ (Nat.mod_lt _ (by omega)) h
      have h6 := next hb
      have h7 := next hc
      omega
    refine ⟨d j b :: d j ((c + 1) % n) :: l, by simp [h1]; omega, ?_, fun q hq => ?_⟩
    · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => old _ h r1, h2⟩⟩
      rcases List.mem_cons.1 h with h | h
      · exact ne h
      · exact old _ h r2
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨j, by omega, r2⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨j, by omega, r1⟩
      · obtain ⟨t, ht, h4⟩ := h3 q hq
        exact ⟨t, by omega, h4⟩

theorem longest_proof (n k : Nat) (d : Nat → Nat → Nat) (hn : 3 ≤ n) (hd : Dinner n k d) : 2 * k + 1 ≤ n := by
  obtain ⟨l, h1, h2, h3⟩ := hd.met hn (show 0 < n by omega) k (Nat.le_refl k)
  have h4 : ∀ q ∈ l, q ≠ 0 ∧ q < n := fun q hq => by
    obtain ⟨t, ht, c, hc, h⟩ := h3 q hq
    have hs := hd.seating t ht
    have h5 := Nat.mod_lt (c + 1) (show 0 < n by omega)
    have h6 := hs.person c hc
    have h7 := hs.person _ h5
    have h8 := hs.one c hc _ h5
    have h9 := next hc
    omega
  have h5 := (List.nodup_cons.2 ⟨fun h => (h4 0 h).1 rfl, h2⟩).length_le_of_subset (l₂ := List.range n) fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_range.2 (by omega)
    · exact List.mem_range.2 (h4 x hx).2
  simp at h5
  omega

end Dinner
