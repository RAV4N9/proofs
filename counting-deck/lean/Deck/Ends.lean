import Deck.Loops

/-! ### Every deck ends in a loop -/

/-- The deck read as the digits of one number. -/
def code (m : Nat) : List Nat → Nat
  | [] => 0
  | x :: r => x + m * code m r

theorem code_lt (m : Nat) : ∀ d : List Nat, (∀ z ∈ d, z < m) → code m d < m ^ d.length
  | [], _ => by simp [code]
  | x :: r, h => by
    have ih := code_lt m r (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hx := h x (by simp)
    have : m * (code m r + 1) ≤ m * m ^ r.length := Nat.mul_le_mul_left m ih
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (m ^ r.length) m, code]
    rw [Nat.mul_add] at this
    omega

theorem code_inj (m : Nat) : ∀ d e : List Nat, d.length = e.length → (∀ z ∈ d, z < m) → (∀ z ∈ e, z < m) →
    code m d = code m e → d = e
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | x :: r, y :: s, h, h1, h2, h3 => by
    have hx := h1 x (by simp)
    have hy := h2 y (by simp)
    simp only [code] at h3
    have e1 : x = y := by
      have := congrArg (· % m) h3
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    subst e1
    have e2 : code m r = code m s := Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h3)
    rw [code_inj m r s (by simpa using h) (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
      (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) e2]

/-- More than M numbers below M: two are equal. -/
theorem repeats : ∀ (M : Nat) (f : Nat → Nat), (∀ i, i ≤ M → f i < M) → ∃ i j, i < j ∧ j ≤ M ∧ f i = f j
  | 0, f, h => absurd (h 0 (by omega)) (by omega)
  | M + 1, f, h => by
    by_cases hc : ∃ i, i ≤ M ∧ f i = f (M + 1)
    · obtain ⟨i, h1, h2⟩ := hc; exact ⟨i, M + 1, by omega, by omega, h2⟩
    · -- the value f (M + 1) is free for whatever has the value M
      have h' : ∀ i, i ≤ M → f i ≠ f (M + 1) := fun i h1 h2 => hc ⟨i, h1, h2⟩
      obtain ⟨i, j, h1, h2, h3⟩ := repeats M (fun i => if f i = M then f (M + 1) else f i) (by
        intro i hi
        have a1 := h i (by omega); have a2 := h (M + 1) (by omega); have a3 := h' i hi
        show (if f i = M then f (M + 1) else f i) < M
        split <;> omega)
      refine ⟨i, j, h1, by omega, ?_⟩
      have a1 := h' i (by omega); have a2 := h' j (by omega)
      have h3 : (if f i = M then f (M + 1) else f i) = (if f j = M then f (M + 1) else f j) := h3
      split at h3 <;> split at h3 <;> omega

theorem bounded : ∀ d : List Nat, ∃ m, ∀ z ∈ d, z < m
  | [] => ⟨0, by simp⟩
  | x :: r => by
    obtain ⟨m, hm⟩ := bounded r
    refine ⟨x + m + 1, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with h | h
    · omega
    · have := hm z h; omega

theorem reaches_loop (d : List Nat) : ∃ s T, LoopLength (run s d) T := by
  obtain ⟨m, hm⟩ := bounded d
  have hr : ∀ i, ∀ z ∈ run i d, z < m := fun i z hz => hm z (mem_run hz)
  obtain ⟨i, j, h1, -, h3⟩ := repeats (m ^ d.length) (fun i => code m (run i d)) (by
    intro i _
    have := code_lt m _ (hr i)
    simpa using this)
  have h4 := code_inj m _ _ (by simp) (hr i) (hr j) h3
  have h5 : run (j - i) (run i d) = run i d := by
    rw [← run_add, show i + (j - i) = j by omega, ← h4]
  obtain ⟨T, hT⟩ := exists_loop (by omega) h5
  exact ⟨i, T, hT⟩
