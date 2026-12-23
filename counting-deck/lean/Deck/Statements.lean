import Deck.Longest
import Deck.Ends

/-- Whatever deck you start with, after some moves it is on a loop. -/
theorem every_deck_ends_in_a_loop (d : List Nat) : ∃ s T, LoopLength (run s d) T :=
  reaches_loop d

/-- The first conjecture: every loop has a power of two as its length. -/
theorem loop_is_power_of_two (d : List Nat) (T : Nat) (h : LoopLength d T) : ∃ k, T = 2 ^ k := by
  by_cases hd : d = []
  · subst hd
    refine ⟨0, ?_⟩
    have := h.2.2 1 (by omega)
    by_cases h1 : 1 < T
    · exact absurd rfl (this h1)
    · have := h.1; omega
  · obtain ⟨k, h1, -⟩ := loop_main d.length d T rfl hd h.1 h.2.1
    have h2 := per_of_loop h
    exact ⟨k, Nat.dvd_antisymm ((h2.2 _).1 ((h1.2 _).2 (Nat.dvd_refl _))) ((h1.2 _).1 h.2.1)⟩

/-- L is the length of the longest loop among all decks of n cards. -/
def LongestLoop (n L : Nat) : Prop :=
  (∃ d, d.length = n ∧ LoopLength d L) ∧ ∀ d T, d.length = n → LoopLength d T → T ≤ L

/-- The second conjecture: with n cards, n not 2, the longest loop has 2^⌊(n-1)/2⌋ moves.
(Division of whole numbers rounds down.) -/
theorem longest_loop (n : Nat) (h1 : 1 ≤ n) (h2 : n ≠ 2) : LongestLoop n (2 ^ ((n - 1) / 2)) := by
  constructor
  · obtain ⟨d, h3, h4⟩ := exists_long n h1
    exact ⟨d, h3, loop_of_per h4⟩
  · intro d T hn h
    have hd : d ≠ [] := by intro e; subst e; simp at hn; omega
    obtain ⟨k, h3, h4, -⟩ := loop_main n d T hn hd h.1 h.2.1
    have h5 : T ∣ 2 ^ k := ((per_of_loop h).2 _).1 ((h3.2 _).2 (Nat.dvd_refl _))
    exact Nat.le_trans (Nat.le_of_dvd h3.1 h5) (Nat.pow_le_pow_right (by omega) (by omega))

/-- The exception: with two cards the longest loop has 2 moves. -/
theorem longest_loop_two : LongestLoop 2 2 := by
  constructor
  · exact ⟨[0, 1], rfl, loop_of_per (per_two (by decide) (by decide))⟩
  · intro d T hn h
    have hd : d ≠ [] := by intro e; subst e; simp at hn
    obtain ⟨k, h3, h4, -⟩ := loop_main 2 d T hn hd h.1 h.2.1
    have h5 : T ∣ 2 ^ k := ((per_of_loop h).2 _).1 ((h3.2 _).2 (Nat.dvd_refl _))
    have h6 : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans (Nat.le_of_dvd h3.1 h5) h6
