import Deck.Loops

/-! ### Building long loops -/

/-- Weave two cards of a new colour into the top of a deck. -/
def weave (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x :: r => a :: x :: a :: r

/-- On its loop of T moves, the top card always has a companion that is not the very next card. -/
def Good (d : List Nat) (T : Nat) : Prop :=
  Per d T ∧ ∀ t, ∃ c y r, run t d = c :: y :: r ∧ c ∈ r

theorem below_new {a : Nat} (y : Nat) (r : List Nat) (h : a ∉ y :: r) :
    below a (a :: y :: r) = a :: y :: a :: r := by
  simp [below, h, tuck]

theorem below_cons {c x : Nat} {r : List Nat} (h : c ∈ r) : below c (x :: r) = x :: below c r := by
  simp [below, h]

theorem weave_move1 {a c y : Nat} {r : List Nat} (h : a ∉ c :: y :: r) :
    move (weave a (c :: y :: r)) = c :: a :: y :: a :: r := by
  have h1 : a ∉ y :: r := fun h' => h (List.mem_cons_of_mem _ h')
  have : move (weave a (c :: y :: r)) = (below a (a :: c :: a :: y :: r)).tail := rfl
  rw [this, below_cons (by simp), below_cons (by simp), below_new _ _ h1]
  rfl

theorem weave_move2 {a c y : Nat} {r : List Nat} (h : a ∉ c :: y :: r) (hc : c ∈ r) :
    move (move (weave a (c :: y :: r))) = weave a (move (c :: y :: r)) := by
  rw [weave_move1 h]
  have h1 : move (c :: a :: y :: a :: r) = (below c (c :: a :: y :: a :: r)).tail := rfl
  have h2 : move (c :: y :: r) = (below c (c :: y :: r)).tail := rfl
  rw [h1, h2, below_cons (by simp [hc]), below_cons (by simp [hc]), below_cons (by simp [hc]), below_cons hc,
    below_cons (by simp [hc]), below_cons hc]
  rfl

theorem weave_good {a : Nat} {d : List Nat} {T : Nat} (ha : a ∉ d) (h : Good d T) : Good (weave a d) (2 * T) := by
  obtain ⟨hP, hC⟩ := h
  have hrun : ∀ i, run (2 * i) (weave a d) = weave a (run i d) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      show move (move (run (2 * i) (weave a d))) = weave a (move (run i d))
      obtain ⟨c, y, r, h1, h2⟩ := hC i
      have hn : a ∉ c :: y :: r := by rw [← h1]; exact fun h => ha (mem_run h)
      rw [ih, h1, weave_move2 hn h2]
  have hodd : ∀ i, ∃ c y r, run (2 * i + 1) (weave a d) = c :: a :: y :: a :: r ∧ c ∈ r ∧ c ≠ a := by
    intro i
    obtain ⟨c, y, r, h1, h2⟩ := hC i
    have hn : a ∉ c :: y :: r := by rw [← h1]; exact fun h => ha (mem_run h)
    refine ⟨c, y, r, ?_, h2, ?_⟩
    · show move (run (2 * i) (weave a d)) = _
      rw [hrun, h1, weave_move1 hn]
    · intro e; exact hn (by simp [e])
  refine ⟨⟨by have := hP.1; omega, fun s => ⟨fun e => ?_, ?_⟩⟩, fun t => ?_⟩
  · obtain ⟨c0, y0, r0, h1, -⟩ := hC 0
    have h1 : d = c0 :: y0 :: r0 := h1
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · have h2 := hrun (s / 2)
      rw [show 2 * (s / 2) = s by omega, e] at h2
      obtain ⟨c, y, r, h3, -⟩ := hC (s / 2)
      have h4 : run (s / 2) d = d := by
        rw [h3, h1] at h2 ⊢
        simp only [weave, List.cons.injEq, true_and] at h2
        rw [h2.1, h2.2.1, h2.2.2]
      obtain ⟨k, hk⟩ := (hP.2 _).1 h4
      exact ⟨k, by rw [Nat.mul_assoc, ← hk]; omega⟩
    · exfalso
      obtain ⟨c, y, r, h3, -, h4⟩ := hodd (s / 2)
      rw [show 2 * (s / 2) + 1 = s by omega, e, h1] at h3
      simp only [weave, List.cons.injEq] at h3
      exact h4 h3.1.symm
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_assoc, hrun, (hP.2 _).2 ⟨k, rfl⟩]
  · rcases Nat.mod_two_eq_zero_or_one t with hs | hs
    · obtain ⟨c, y, r, h1, -⟩ := hC (t / 2)
      have h2 := hrun (t / 2)
      rw [show 2 * (t / 2) = t by omega, h1] at h2
      exact ⟨a, c, a :: y :: r, h2, by simp⟩
    · obtain ⟨c, y, r, h3, h4, -⟩ := hodd (t / 2)
      rw [show 2 * (t / 2) + 1 = t by omega] at h3
      exact ⟨c, a, y :: a :: r, h3, by simp [h4]⟩

/-- One single card of a new colour on top doubles the loop as well. -/
theorem single_double {a : Nat} {d : List Nat} {T : Nat} (ha : a ∉ d) (h : Good d T) : Per (a :: d) (2 * T) := by
  obtain ⟨hP, hC⟩ := h
  have h1 : ∀ c y r, a ∉ c :: y :: r → move (a :: c :: y :: r) = c :: a :: y :: r := by
    intro c y r hn
    show (below a (a :: c :: y :: r)).tail = _
    rw [below_new _ _ hn]; rfl
  have hstep : ∀ c y r, a ∉ c :: y :: r → c ∈ r → move (c :: a :: y :: r) = a :: move (c :: y :: r) := by
    intro c y r hn hc
    show (below c (c :: a :: y :: r)).tail = a :: (below c (c :: y :: r)).tail
    rw [below_cons (by simp [hc]), below_cons (by simp [hc]), below_cons hc, below_cons (by simp [hc]), below_cons hc]
    rfl
  have hrun : ∀ i, run (2 * i) (a :: d) = a :: run i d := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      show move (move (run (2 * i) (a :: d))) = a :: move (run i d)
      obtain ⟨c, y, r, h2, h3⟩ := hC i
      have hn : a ∉ c :: y :: r := by rw [← h2]; exact fun h => ha (mem_run h)
      rw [ih, h2, h1 _ _ _ hn, hstep _ _ _ hn h3]
  refine ⟨by have := hP.1; omega, fun s => ⟨fun e => ?_, ?_⟩⟩
  · rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · have h2 := hrun (s / 2)
      rw [show 2 * (s / 2) = s by omega, e] at h2
      have h4 : run (s / 2) d = d := by simpa using h2.symm
      obtain ⟨k, hk⟩ := (hP.2 _).1 h4
      exact ⟨k, by rw [Nat.mul_assoc, ← hk]; omega⟩
    · exfalso
      obtain ⟨c, y, r, h2, -⟩ := hC (s / 2)
      have hn : a ∉ c :: y :: r := by rw [← h2]; exact fun h => ha (mem_run h)
      have h3 : run (2 * (s / 2) + 1) (a :: d) = move (run (2 * (s / 2)) (a :: d)) := rfl
      rw [show 2 * (s / 2) + 1 = s by omega, e, hrun, h2, h1 _ _ _ hn] at h3
      simp only [List.cons.injEq] at h3
      exact hn (by simp [h3.1])
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_assoc, hrun, (hP.2 _).2 ⟨k, rfl⟩]

/-- 0 1 0 1 on top, m idle cards of colour 2 below, and k further colours woven in. -/
def tower (m : Nat) : Nat → List Nat
  | 0 => 0 :: 1 :: 0 :: 1 :: List.replicate m 2
  | k + 1 => weave (k + 3) (tower m k)

theorem per_two {d : List Nat} (h1 : move d ≠ d) (h2 : move (move d) = d) : Per d 2 := by
  refine per_of_loop ⟨by omega, h2, fun s h3 h4 => ?_⟩
  have : s = 1 := by omega
  subst this
  exact h1

theorem base_good (m : Nat) : Good (tower m 0) 2 := by
  have h0 : 0 ∉ 1 :: List.replicate m 2 := by simp [List.mem_replicate]
  have h1 : 1 ∉ 0 :: List.replicate m 2 := by simp [List.mem_replicate]
  have e0 : move (0 :: 1 :: 0 :: 1 :: List.replicate m 2) = 1 :: 0 :: 1 :: 0 :: List.replicate m 2 := by
    show (below 0 (0 :: 1 :: 0 :: 1 :: List.replicate m 2)).tail = _
    rw [below_cons (by simp), below_cons (by simp), below_new _ _ h0]; rfl
  have e1 : move (1 :: 0 :: 1 :: 0 :: List.replicate m 2) = 0 :: 1 :: 0 :: 1 :: List.replicate m 2 := by
    show (below 1 (1 :: 0 :: 1 :: 0 :: List.replicate m 2)).tail = _
    rw [below_cons (by simp), below_cons (by simp), below_new _ _ h1]; rfl
  have hp : Per (tower m 0) 2 := by
    apply per_two
    · rw [tower, e0]; simp
    · rw [tower, e0, e1]
  refine ⟨hp, fun t => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one t with hs | hs
  · rw [(hp.2 t).2 (Nat.dvd_of_mod_eq_zero hs)]
    exact ⟨0, 1, _, rfl, by simp⟩
  · have : run t (tower m 0) = move (run (2 * (t / 2)) (tower m 0)) := by
      show _ = run (2 * (t / 2) + 1) (tower m 0)
      rw [show 2 * (t / 2) + 1 = t by omega]
    rw [this, (hp.2 _).2 ⟨_, rfl⟩, tower, e0]
    exact ⟨1, 0, _, rfl, by simp⟩

theorem tower_small (m : Nat) : ∀ k, ∀ z ∈ tower m k, z < k + 3
  | 0 => by
    intro z hz
    simp only [tower, List.mem_cons, List.mem_replicate] at hz
    omega
  | k + 1 => by
    intro z hz
    have ih := tower_small m k
    simp only [tower] at hz
    cases h : tower m k with
    | nil => rw [h] at hz; simp [weave] at hz; omega
    | cons x r =>
      rw [h] at hz ih
      simp only [weave, List.mem_cons] at hz
      rcases hz with hz | hz | hz | hz
      · omega
      · have := ih z (by simp [hz]); omega
      · omega
      · have := ih z (by simp [hz]); omega

theorem tower_good (m : Nat) : ∀ k, Good (tower m k) (2 ^ (k + 1))
  | 0 => base_good m
  | k + 1 => by
    have := weave_good (a := k + 3) (fun h => by have := tower_small m k _ h; omega) (tower_good m k)
    rwa [← Nat.mul_comm, ← Nat.pow_succ] at this

theorem tower_length (m : Nat) : ∀ k, (tower m k).length = 2 * k + 4 + m
  | 0 => by simp [tower]; omega
  | k + 1 => by
    have ih := tower_length m k
    cases h : tower m k with
    | nil => rw [h] at ih; simp at ih; omega
    | cons x r => rw [h] at ih; simp [tower, h, weave] at ih ⊢; omega

theorem exists_long (n : Nat) (hn : 1 ≤ n) : ∃ d, d.length = n ∧ Per d (2 ^ ((n - 1) / 2)) := by
  have hone : ∀ d, move d = d → Per d 1 := fun d h => per_of_loop ⟨by omega, h, fun s _ _ => by omega⟩
  match n, hn with
  | 1, _ => exact ⟨[0], rfl, hone _ (by decide)⟩
  | 2, _ => exact ⟨[0, 0], rfl, hone _ (by decide)⟩
  | 3, _ => exact ⟨[0, 1, 2], rfl, per_two (by decide) (by decide)⟩
  | 4, _ => exact ⟨[0, 1, 2, 2], rfl, per_two (by decide) (by decide)⟩
  | n + 5, _ =>
    refine ⟨(n / 2 + 3) :: tower (n % 2) (n / 2), by simp [tower_length]; omega, ?_⟩
    have := single_double (a := n / 2 + 3) (fun h => by have := tower_small _ _ _ h; omega) (tower_good (n % 2) (n / 2))
    rw [← Nat.mul_comm, ← Nat.pow_succ] at this
    rwa [show (n + 5 - 1) / 2 = n / 2 + 1 + 1 by omega]
