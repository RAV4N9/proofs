import Reverse.Defs
/-! Reverse the digits, add 1: the proofs. -/
namespace ReverseAddOne

theorem iter_add {α : Type} (f : α → α) (s t : Nat) (x : α) :
    iter f (s + t) x = iter f t (iter f s x) := by
  induction s generalizing x with
  | zero => simp [iter]
  | succ s ih => rw [Nat.succ_add]; exact ih (f x)

theorem iter_succ' {α : Type} (f : α → α) (t : Nat) (x : α) :
    iter f (t + 1) x = f (iter f t x) := by rw [iter_add]; rfl

def Reach {α : Type} (f : α → α) (x y : α) : Prop := ∃ t, iter f t x = y

theorem Reach.refl {α : Type} (f : α → α) (x : α) : Reach f x x := ⟨0, rfl⟩
theorem Reach.trans {α : Type} {f : α → α} {x y z : α} (h : Reach f x y) (k : Reach f y z) :
    Reach f x z := by
  obtain ⟨s, hs⟩ := h; obtain ⟨t, ht⟩ := k
  exact ⟨s + t, by rw [iter_add, hs, ht]⟩
theorem Reach.step {α : Type} {f : α → α} {x y z : α} (h : Reach f x y) (k : f y = z) :
    Reach f x z := h.trans ⟨1, k⟩

/-! ## Counting: a map on {0..N-1} that reaches everything is a single N-cycle -/

theorem surj_le : ∀ (N p : Nat) (h : Nat → Nat), (∀ y, y < N → ∃ t, t < p ∧ h t = y) → N ≤ p := by
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro p h H
    obtain ⟨t0, ht0, e0⟩ := H N (by omega)
    have := ih (p - 1) (fun t => if t < t0 then h t else h (t + 1)) (by
      intro y hy
      obtain ⟨t, ht, e⟩ := H y (by omega)
      have hne : t ≠ t0 := by intro h'; subst h'; omega
      by_cases hlt : t < t0
      · exact ⟨t, by omega, by simp [hlt, e]⟩
      · refine ⟨t - 1, by omega, ?_⟩
        have h1 : ¬ (t - 1 < t0) := by omega
        have h2 : t - 1 + 1 = t := by omega
        simp [h1, h2, e])
    omega

theorem least (P : Nat → Prop) : ∀ n, P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : ∃ k, k < n ∧ P k
    · obtain ⟨k, hk, hp⟩ := h; exact ih k hk hp
    · exact ⟨n, hn, fun k hk hp => h ⟨k, hk, hp⟩⟩

theorem singleCycle_of_reach (N : Nat) (f : Nat → Nat) (hN : 0 < N)
    (hf : ∀ x, x < N → f x < N)
    (hinj : ∀ x y, x < N → y < N → f x = f y → x = y)
    (h0 : ∃ z, z < N ∧ f z = 0)
    (H : ∀ y, y < N → Reach f 0 y) : SingleCycle N f := by
  have hit : ∀ t x, x < N → iter f t x < N := by
    intro t; induction t with
    | zero => intro x hx; exact hx
    | succ t ih => intro x hx; exact ih _ (hf x hx)
  have cancel : ∀ i x y, x < N → y < N → iter f i x = iter f i y → x = y := by
    intro i; induction i with
    | zero => intro x y _ _ h; exact h
    | succ i ih => intro x y hx hy h; exact hinj x y hx hy (ih _ _ (hf x hx) (hf y hy) h)
  obtain ⟨z, hz, fz⟩ := h0
  obtain ⟨q, hq⟩ := H z hz
  have hq0 : iter f (q + 1) 0 = 0 := by rw [iter_succ', hq, fz]
  have mult : ∀ (p x : Nat), iter f p x = x → ∀ k, iter f (k * p) x = x := by
    intro p x h k; induction k with
    | zero => simp [iter]
    | succ k ih => rw [Nat.succ_mul, iter_add, ih, h]
  intro x hx
  obtain ⟨s, hs⟩ := H x hx
  -- x reaches everything
  have back : Reach f x 0 := by
    refine ⟨s * (q + 1) - s, ?_⟩
    have h1 : s ≤ s * (q + 1) := Nat.le_mul_of_pos_right s (by omega)
    rw [← hs, ← iter_add, Nat.add_sub_cancel' h1]
    exact mult _ _ hq0 s
  have all : ∀ y, y < N → Reach f x y := fun y hy => back.trans (H y hy)
  have hper : iter f (q + 1) x = x := by
    rw [← hs, ← iter_add, Nat.add_comm, iter_add, hq0]
  obtain ⟨p, ⟨hp0, hp⟩, hmin⟩ := least (fun p => 0 < p ∧ iter f p x = x) (q + 1) ⟨by omega, hper⟩
  have red : ∀ y, y < N → ∃ t, t < p ∧ iter f t x = y := by
    intro y hy
    obtain ⟨t, ht⟩ := all y hy
    refine ⟨t % p, Nat.mod_lt _ hp0, ?_⟩
    have e : iter f (t / p * p + t % p) x = y := by rw [Nat.div_add_mod' t p]; exact ht
    rw [iter_add, mult p x hp] at e; exact e
  have inj : ∀ i j, i < j → j < p → iter f i x ≠ iter f j x := by
    intro i j hij hj h
    have e : j = (j - i) + i := by omega
    rw [e, iter_add] at h
    have := cancel i x _ hx (hit _ x hx) h
    exact hmin (j - i) (by omega) ⟨by omega, this.symm⟩
  have inj' : ∀ i j, i < p → j < p → iter f i x = iter f j x → i = j := by
    intro i j hi hj h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · exact absurd h (inj i j h' hj)
    · exact h'
    · exact absurd h.symm (inj j i h' hi)
  have le1 : N ≤ p := surj_le N p (fun t => iter f t x) red
  have le2 : p ≤ N := by
    classical
    refine surj_le p N (fun y => if h : ∃ t, t < p ∧ iter f t x = y then Classical.choose h else 0) ?_
    intro t ht
    refine ⟨iter f t x, hit t x hx, ?_⟩
    have h : ∃ t', t' < p ∧ iter f t' x = iter f t x := ⟨t, ht, rfl⟩
    have hc := Classical.choose_spec h
    simp only [dite_eq_left h]
    exact inj' _ _ hc.1 ht hc.2
  have e : p = N := by omega
  subst e
  refine ⟨hp, fun y hy => ?_⟩
  obtain ⟨t, ht, ety⟩ := red y hy
  exact ⟨t, ⟨ht, ety⟩, fun s ⟨h1, h2⟩ => inj' s t h1 ht (by rw [h2, ety])⟩

/-! ## One layer: a new first digit a and last digit c around a middle word m < M -/

def enc (B M a m c : Nat) : Nat := (a * M + m) * B + c

theorem enc_lt {B M a m c : Nat} (ha : a < B) (hm : m < M) (hc : c < B) :
    enc B M a m c < B * M * B := by
  have h1 : a * M + m < B * M := by
    have : (a + 1) * M ≤ B * M := Nat.mul_le_mul_right M ha
    rw [Nat.succ_mul] at this; omega
  have h2 : (a * M + m + 1) * B ≤ B * M * B := Nat.mul_le_mul_right B h1
  rw [Nat.succ_mul] at h2; unfold enc; omega

theorem dec_c {B M a m c : Nat} (hc : c < B) : enc B M a m c % B = c := by
  unfold enc; rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hc

theorem dec_hi {B M a m c : Nat} (hc : c < B) : enc B M a m c / B = a * M + m := by
  unfold enc
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]

theorem dec_m {B M a m c : Nat} (hm : m < M) (hc : c < B) : enc B M a m c / B % M = m := by
  rw [dec_hi hc, Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hm

theorem dec_a {B M a m c : Nat} (hm : m < M) (hc : c < B) : enc B M a m c / B / M = a := by
  rw [dec_hi hc, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, Nat.add_zero]

theorem exists_enc {B M x : Nat} (hB : 0 < B) (hM : 0 < M) (hx : x < B * M * B) :
    ∃ a m c, a < B ∧ m < M ∧ c < B ∧ x = enc B M a m c := by
  refine ⟨x / B / M, x / B % M, x % B, ?_, Nat.mod_lt _ hM, Nat.mod_lt _ hB, ?_⟩
  · apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm B, Nat.mul_comm M]; exact hx
  · unfold enc; rw [Nat.div_add_mod', Nat.div_add_mod']

/-- reversal of a word with outer digits, from the reversal r of its middle -/
def wrap (B M : Nat) (r : Nat → Nat) (x : Nat) : Nat :=
  enc B M (x % B) (r (x / B % M)) (x / B / M)

theorem wrap_enc {B M a m c : Nat} (r : Nat → Nat) (hm : m < M) (hc : c < B) :
    wrap B M r (enc B M a m c) = enc B M c (r m) a := by
  unfold wrap; rw [dec_c hc, dec_m hm hc, dec_a hm hc]

/-- "reverse, then add 1", on {0..N-1} -/
def radd (N : Nat) (r : Nat → Nat) (x : Nat) : Nat := (r x + 1) % N

/-- What the induction carries: reversal is an involution, everything is reached from 0,
    and the numbers can be coloured in two colours that alternate along the walk. -/
structure Good (M : Nat) (r : Nat → Nat) : Prop where
  pos : 0 < M
  lt : ∀ m, m < M → r m < M
  invol : ∀ m, m < M → r (r m) = m
  reach : ∀ m, m < M → Reach (radd M r) 0 m
  colour : ∃ ε : Nat → Bool, ∀ m, m < M → ε (radd M r m) = !ε m

section layer
variable {B M : Nat} {r : Nat → Nat}

/-- no carry -/
theorem step1 {a m c : Nat} (hr : ∀ m, m < M → r m < M) (ha : a + 1 < B) (hm : m < M) (hc : c < B) :
    radd (B * M * B) (wrap B M r) (enc B M a m c) = enc B M c (r m) (a + 1) := by
  unfold radd; rw [wrap_enc r hm hc]
  exact Nat.mod_eq_of_lt (enc_lt hc (hr m hm) ha)

/-- carry stops inside the middle -/
theorem step2 {a m c : Nat} (ha : a + 1 = B) (hm : m < M) (hc : c < B) (h : r m + 1 < M) :
    radd (B * M * B) (wrap B M r) (enc B M a m c) = enc B M c (r m + 1) 0 := by
  unfold radd; rw [wrap_enc r hm hc]
  have e : enc B M c (r m) a + 1 = enc B M c (r m + 1) 0 := by
    unfold enc; rw [← Nat.add_assoc, Nat.succ_mul]; omega
  rw [e]; exact Nat.mod_eq_of_lt (enc_lt hc h (by omega))

/-- carry runs through the middle to the front -/
theorem step3 {a m c : Nat} (ha : a + 1 = B) (hm : m < M) (hc : c < B) (h : r m + 1 = M) :
    radd (B * M * B) (wrap B M r) (enc B M a m c) = enc B M ((c + 1) % B) 0 0 := by
  unfold radd; rw [wrap_enc r hm hc]
  have e : enc B M c (r m) a + 1 = (c + 1) * M * B := by
    unfold enc
    have : (c + 1) * M = c * M + r m + 1 := by rw [Nat.succ_mul]; omega
    rw [this, Nat.succ_mul]; omega
  rw [e]
  by_cases hc' : c + 1 < B
  · rw [Nat.mod_eq_of_lt hc']
    have := enc_lt (B := B) (M := M) (a := c + 1) (m := 0) (c := 0) hc' (by omega) (by omega)
    unfold enc at this ⊢; simp only [Nat.add_zero] at this ⊢
    exact Nat.mod_eq_of_lt this
  · have : c + 1 = B := by omega
    rw [this]; simp [enc]

/-- The climb: two steps raise the first and the last digit by one each. -/
theorem climb (hr : ∀ m, m < M → r m < M) (hi : ∀ m, m < M → r (r m) = m) {a m : Nat} (hm : m < M) :
    ∀ j, a + j < B → Reach (radd (B * M * B) (wrap B M r)) (enc B M a m 0) (enc B M (a + j) m j) := by
  intro j
  induction j with
  | zero => intro _; exact Reach.refl _ _
  | succ j ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := h1.step (step1 hr (a := a + j) (c := j) (by omega) hm (by omega))
    have h3 := h2.step (step1 hr (a := j) (c := a + j + 1) (by omega) (hr m hm) (by omega))
    rw [hi m hm] at h3; exact h3

theorem climb' (hr : ∀ m, m < M → r m < M) (hi : ∀ m, m < M → r (r m) = m) {a m : Nat} (hm : m < M)
    (j : Nat) (h : a + j + 1 < B) :
    Reach (radd (B * M * B) (wrap B M r)) (enc B M a m 0) (enc B M j (r m) (a + j + 1)) :=
  (climb hr hi hm j (by omega)).step (step1 hr (by omega) hm (by omega))

/-- First return to "last digit 0", carry not reaching the front: a becomes B-1-a. -/
theorem ret (hr : ∀ m, m < M → r m < M) (hi : ∀ m, m < M → r (r m) = m) {a m : Nat} (ha : a < B)
    (hm : m < M) (h : r m + 1 < M) :
    Reach (radd (B * M * B) (wrap B M r)) (enc B M a m 0) (enc B M (B - 1 - a) (r m + 1) 0) := by
  have h1 := climb (B := B) hr hi (a := a) hm (B - 1 - a) (by omega)
  exact h1.step (step2 (by omega) hm (by omega) h)

/-- First return, carry reaching the front: a becomes B-a. -/
theorem ret' (hr : ∀ m, m < M → r m < M) (hi : ∀ m, m < M → r (r m) = m) {a m : Nat} (ha : a < B)
    (hm : m < M) (h : r m + 1 = M) :
    Reach (radd (B * M * B) (wrap B M r)) (enc B M a m 0) (enc B M ((B - 1 - a + 1) % B) 0 0) := by
  have h1 := climb (B := B) hr hi (a := a) hm (B - 1 - a) (by omega)
  exact h1.step (step3 (by omega) hm (by omega) h)

theorem radd_lt (h : r m + 1 < M) : radd M r m = r m + 1 := Nat.mod_eq_of_lt h
theorem radd_top (h : r m + 1 = M) : radd M r m = 0 := by unfold radd; rw [h, Nat.mod_self]

/-- One more pair of outer digits keeps everything good. B may be odd; the middle colouring does the work. -/
theorem Good.wrap (hB : 0 < B) (G : Good M r) : Good (B * M * B) (wrap B M r) := by
  obtain ⟨hM, hr, hi, hreach, ε0, hε0⟩ := G
  -- normalise the colouring: ε 0 = false
  obtain ⟨ε, hε, ez⟩ : ∃ ε : Nat → Bool, (∀ m, m < M → ε (radd M r m) = !ε m) ∧ ε 0 = false := by
    refine ⟨fun m => ε0 m ^^ ε0 0, fun m hm => ?_, by simp⟩
    show (ε0 (radd M r m) ^^ ε0 0) = !(ε0 m ^^ ε0 0)
    rw [hε0 m hm]; cases ε0 m <;> cases ε0 0 <;> rfl
  -- the straightened first digit
  let φ : Nat → Nat → Nat := fun u m => if ε m then B - 1 - u else u
  have φlt : ∀ u m, u < B → φ u m < B := by intro u m hu; simp only [φ]; split <;> omega
  have φφ : ∀ u m, u < B → φ (φ u m) m = u := by
    intro u m hu; simp only [φ]; split <;> omega
  let F := radd (B * M * B) (ReverseAddOne.wrap B M r)
  -- along the middle walk u stays fixed
  have along : ∀ u, u < B → ∀ t, iter (radd M r) t 0 < M ∧
      Reach F (enc B M u 0 0) (enc B M (φ u (iter (radd M r) t 0)) (iter (radd M r) t 0) 0) := by
    intro u hu t
    induction t with
    | zero => refine ⟨hM, ?_⟩; simp only [iter, φ, ez]; exact Reach.refl _ _
    | succ t ih =>
      obtain ⟨hlt, hR⟩ := ih
      rw [iter_succ']
      generalize iter (radd M r) t 0 = m at hlt hR
      refine ⟨Nat.mod_lt _ hM, ?_⟩
      have hle := hr m hlt
      by_cases h : r m + 1 < M
      · have e := hε m hlt
        rw [radd_lt h] at e ⊢
        have h2 := hR.trans (ret hr hi (φlt u m hu) hlt h)
        have : φ u (r m + 1) = B - 1 - φ u m := by
          simp only [φ, e]; cases ε m <;> simp <;> omega
        rw [this]; exact h2
      · rw [radd_top (by omega)]
        simp only [φ, ez]; exact Reach.refl _ _
  have along' : ∀ u m, u < B → m < M → Reach F (enc B M u 0 0) (enc B M (φ u m) m 0) := by
    intro u m hu hm
    obtain ⟨t, ht⟩ := hreach m hm
    have := (along u hu t).2
    rw [ht] at this; exact this
  -- a full round of the middle adds one to u
  have carry : ∀ u, u + 1 < B → Reach F (enc B M u 0 0) (enc B M (u + 1) 0 0) := by
    intro u hu
    have hs : r (M - 1) < M := hr _ (by omega)
    have hs' : r (r (M - 1)) + 1 = M := by rw [hi _ (by omega)]; omega
    have e := hε _ hs
    rw [radd_top hs', ez] at e
    have e' : ε (r (M - 1)) = true := by
      revert e; cases ε (r (M - 1)) <;> simp
    have h1 := along' u _ (by omega) hs
    have h2 := h1.trans (ret' hr hi (φlt u _ (by omega)) hs hs')
    have : (B - 1 - φ u (r (M - 1)) + 1) % B = u + 1 := by
      have : B - 1 - φ u (r (M - 1)) + 1 = u + 1 := by simp only [φ, e']; simp; omega
      rw [this]; exact Nat.mod_eq_of_lt hu
    rw [this] at h2; exact h2
  have base : ∀ u, u < B → Reach F 0 (enc B M u 0 0) := by
    intro u; induction u with
    | zero => intro _; exact ⟨0, by simp [iter, enc]⟩
    | succ u ih => intro hu; exact (ih (by omega)).trans (carry u hu)
  have zero : ∀ a m, a < B → m < M → Reach F 0 (enc B M a m 0) := by
    intro a m ha hm
    have := (base _ (φlt a m ha)).trans (along' _ m (φlt a m ha) hm)
    rw [φφ a m ha] at this; exact this
  refine ⟨Nat.mul_pos (Nat.mul_pos hB hM) hB, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hB hM hx
    rw [wrap_enc r hm hc]; exact enc_lt hc (hr m hm) ha
  · intro x hx
    obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hB hM hx
    rw [wrap_enc r hm hc, wrap_enc r (hr m hm) ha, hi m hm]
  · intro x hx
    obtain ⟨p, m, q, hp, hm, hq, rfl⟩ := exists_enc hB hM hx
    by_cases h : q ≤ p
    · have h1 := climb (B := B) hr hi (a := p - q) hm q (by omega)
      rw [Nat.sub_add_cancel h] at h1
      exact (zero _ m (by omega) hm).trans h1
    · have h1 := climb' (B := B) hr hi (a := q - 1 - p) (hr m hm) p (by omega)
      rw [hi m hm, show q - 1 - p + p + 1 = q by omega] at h1
      exact (zero _ _ (by omega) (hr m hm)).trans h1
  · -- the new colouring: compare the first and the last digit
    refine ⟨fun x => if x % B ≤ x / B / M then ε (x / B % M) else !ε (r (x / B % M)), ?_⟩
    intro x hx
    obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hB hM hx
    have hrm := hr m hm
    have e := hε m hm
    by_cases h1 : a + 1 < B
    · rw [step1 hr h1 hm hc]
      simp only [dec_c hc, dec_m hm hc, dec_a hm hc, dec_c h1, dec_m hrm h1, dec_a hrm h1, hi m hm]
      by_cases h : c ≤ a
      · have h' : ¬ (a + 1 ≤ c) := by omega
        simp [h, h']
      · have h' : a + 1 ≤ c := by omega
        simp [h, h']
    · have h1 : a + 1 = B := by omega
      have hca : c ≤ a := by omega
      by_cases h : r m + 1 < M
      · rw [step2 h1 hm hc h]
        rw [radd_lt h] at e
        simp only [dec_c hc, dec_m hm hc, dec_a hm hc, dec_c hB, dec_m h hB, dec_a h hB]
        simp [hca, e]
      · have h : r m + 1 = M := by omega
        rw [step3 h1 hm hc h]
        rw [radd_top h] at e
        simp only [dec_c hc, dec_m hm hc, dec_a hm hc, dec_c hB, dec_m hM hB, dec_a hM hB]
        simp [hca, e]

end layer

theorem Good.singleCycle {M : Nat} {r : Nat → Nat} (G : Good M r) : SingleCycle M (radd M r) := by
  have hpos := G.pos
  refine singleCycle_of_reach M _ hpos (fun x _ => Nat.mod_lt _ hpos) ?_ ?_ G.reach
  · intro x y hx hy h
    have h1 := G.lt x hx; have h2 := G.lt y hy
    have : r x = r y := by
      unfold radd at h
      by_cases a1 : r x + 1 < M
      · by_cases a2 : r y + 1 < M
        · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at h; omega
        · have : r y + 1 = M := by omega
          rw [Nat.mod_eq_of_lt a1, this, Nat.mod_self] at h; omega
      · have a1 : r x + 1 = M := by omega
        by_cases a2 : r y + 1 < M
        · rw [Nat.mod_eq_of_lt a2, a1, Nat.mod_self] at h; omega
        · omega
    rw [← G.invol x hx, ← G.invol y hy, this]
  · refine ⟨r (M - 1), G.lt _ (by omega), ?_⟩
    unfold radd; rw [G.invol _ (by omega), Nat.sub_add_cancel hpos, Nat.mod_self]

/-- One digit, even radix: x ↦ x+1, coloured by parity. -/
theorem good_one {b : Nat} (hb : 0 < b) (he : b % 2 = 0) : Good b (fun x => x) := by
  refine ⟨hb, fun _ h => h, fun _ _ => rfl, ?_, ⟨fun x => x % 2 == 1, ?_⟩⟩
  · intro m; induction m with
    | zero => intro _; exact Reach.refl _ _
    | succ m ih => intro h; exact (ih (by omega)).step (Nat.mod_eq_of_lt h)
  · intro m hm
    show ((m + 1) % b % 2 == 1) = !(m % 2 == 1)
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero he)]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have : (m + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (m + 1) % 2 = 0 := by omega
      simp [h, this]

/-! ## Mixed radices: middle radix b0, then pairs of outer radices -/

theorem mixed (b0 : Nat) (h0 : 0 < b0) (he : b0 % 2 = 0) (bs : List Nat) (hbs : ∀ B ∈ bs, 0 < B) :
    SingleCycle (size b0 bs) (radd (size b0 bs) (mrev b0 bs)) := by
  suffices h : Good (size b0 bs) (mrev b0 bs) from h.singleCycle
  induction bs with
  | nil => exact good_one h0 he
  | cons B bs ih =>
    exact Good.wrap (hbs B (by simp)) (ih fun B' h => hbs B' (by simp [h]))

/-! ## Uniform base b, n digits -/

theorem rev_top (b : Nat) : ∀ n a y, y < b ^ n → rev b (n + 1) (a * b ^ n + y) = rev b n y * b + a % b := by
  intro n; induction n with
  | zero => intro a y hy; simp at hy; simp [rev, hy]
  | succ n ih =>
    intro a y hy
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hy
      · exact h
    have e : a * b ^ (n + 1) + y = b * (a * b ^ n) + y := by
      rw [Nat.pow_succ]; simp [Nat.mul_comm, Nat.mul_left_comm]
    have h1 : (a * b ^ (n + 1) + y) % b = y % b := by rw [e, Nat.mul_add_mod]
    have h2 : (a * b ^ (n + 1) + y) / b = a * b ^ n + y / b := by rw [e, Nat.mul_add_div hb]
    have h3 : y / b < b ^ n := by
      apply Nat.div_lt_of_lt_mul; rw [Nat.pow_succ, Nat.mul_comm] at hy; exact hy
    rw [rev, h1, h2, ih a _ h3, rev, Nat.pow_succ, Nat.add_mul, ← Nat.add_assoc, Nat.mul_assoc]

theorem rev_wrap (b n x : Nat) (hb : 0 < b) (hx : x < b * b ^ n * b) :
    rev b (n + 2) x = wrap b (b ^ n) (rev b n) x := by
  have hM : 0 < b ^ n := Nat.pow_pos hb
  obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hb hM hx
  rw [wrap_enc _ hm hc, rev, dec_c hc, dec_hi hc, rev_top b n a m hm, Nat.mod_eq_of_lt ha]
  unfold enc; rw [Nat.add_mul, Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc]

theorem good_congr {N : Nat} {r r' : Nat → Nat} (h : ∀ x, x < N → r x = r' x) (G : Good N r) : Good N r' := by
  obtain ⟨hN, hl, hi, hR, ε, hε⟩ := G
  have hF : ∀ x, x < N → radd N r x = radd N r' x := by intro x hx; unfold radd; rw [h x hx]
  refine ⟨hN, fun m hm => h m hm ▸ hl m hm, ?_, ?_, ε, fun m hm => by rw [← hF m hm]; exact hε m hm⟩
  · intro m hm; rw [← h m hm, ← h _ (hl m hm)]; exact hi m hm
  · intro m hm
    obtain ⟨t, ht⟩ := hR m hm
    refine ⟨t, ?_⟩
    have : ∀ t x, x < N → iter (radd N r') t x = iter (radd N r) t x := by
      intro t; induction t with
      | zero => intros; rfl
      | succ t ih => intro x hx; show iter _ t _ = iter _ t _; rw [← hF x hx]; exact ih _ (Nat.mod_lt _ hN)
    rw [this t 0 hN]; exact ht

theorem good_uniform (b : Nat) (hb : 0 < b) (he : b % 2 = 0) : ∀ k, Good (b ^ (2 * k + 1)) (rev b (2 * k + 1)) := by
  intro k; induction k with
  | zero =>
    have : b ^ (2 * 0 + 1) = b := by simp
    rw [this]
    refine good_congr ?_ (good_one hb he)
    intro x hx; simp [rev, Nat.mod_eq_of_lt hx]
  | succ k ih =>
    have e : b ^ (2 * (k + 1) + 1) = b * b ^ (2 * k + 1) * b := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Nat.pow_succ,
        Nat.pow_succ (m := 2 * k + 1), Nat.mul_comm b]
    rw [e]
    exact good_congr (fun x hx => (rev_wrap b _ x hb hx).symm) (ih.wrap hb)

/-- MAIN THEOREM. Even base b, odd number of digits: "write it backwards, add 1"
    (top number rolls over to 0) is one single cycle through all b^(2k+1) numbers. -/
theorem reverse_add_one_visits_everything (b : Nat) (hb : 0 < b) (he : b % 2 = 0) (k : Nat) :
    SingleCycle (b ^ (2 * k + 1)) (fun x => (rev b (2 * k + 1) x + 1) % b ^ (2 * k + 1)) :=
  (good_uniform b hb he k).singleCycle

/-! ## Leading zeros dropped: every start ends in the cycle 2,3,...,b -/

theorem len_eq (b : Nat) (hb : 2 ≤ b) : ∀ n x, b ^ n ≤ x → x < b ^ (n + 1) → len b x = n + 1 := by
  intro n; induction n with
  | zero => intro x _ h; simp at h; rw [len]; simp; omega
  | succ n ih =>
    intro x h1 h2
    have hbx : b ≤ x := by
      have : b ^ 1 ≤ b ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp at this; omega
    rw [len, dite_eq_left ⟨hb, hbx⟩, ih (x / b)]
    · rw [Nat.le_div_iff_mul_le (by omega)]; exact h1
    · apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; exact h2

theorem rev_lt (b : Nat) (hb : 0 < b) : ∀ n x, rev b n x < b ^ n := by
  intro n; induction n with
  | zero => intro x; simp [rev]
  | succ n ih =>
    intro x
    have h1 := ih (x / b)
    have h2 : (x % b + 1) * b ^ n ≤ b * b ^ n := Nat.mul_le_mul_right _ (Nat.mod_lt x hb)
    rw [Nat.succ_mul] at h2; rw [rev, Nat.pow_succ, Nat.mul_comm (b ^ n)]; omega

theorem rev_pow (b : Nat) (hb : 2 ≤ b) : ∀ n, rev b (n + 1) (b ^ n) = 1 := by
  intro n
  have h := rev_top b n 1 0 (Nat.pow_pos (by omega))
  have z : ∀ n, rev b n 0 = 0 := by intro n; induction n with
    | zero => rfl
    | succ n ih => simp [rev, ih]
  simpa [z, Nat.mod_eq_of_lt hb] using h

theorem revAdd_pow (b : Nat) (hb : 2 ≤ b) (n : Nat) : revAdd b (b ^ n) = 2 := by
  unfold revAdd; rw [len_eq b hb n _ (Nat.le_refl _) (Nat.pow_lt_pow_right (by omega) (by omega)), rev_pow b hb]

theorem revAdd_small (b x : Nat) (hb : 2 ≤ b) (h1 : 1 ≤ x) (h : x < b) : revAdd b x = x + 1 := by
  unfold revAdd; rw [len_eq b hb 0 x (by simpa using h1) (by simpa using h)]
  simp [rev, Nat.mod_eq_of_lt h]

/-- From 2 the walk runs 2,3,...,b and returns to 2 after b-1 steps. -/
theorem revAdd_cycle (b : Nat) (hb : 2 ≤ b) :
    (∀ j, j + 2 ≤ b → iter (revAdd b) j 2 = j + 2) ∧ iter (revAdd b) (b - 1) 2 = 2 := by
  have h : ∀ j, j + 2 ≤ b → iter (revAdd b) j 2 = j + 2 := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih => intro h; rw [iter_succ', ih (by omega), revAdd_small b _ hb (by omega) (by omega)]
  refine ⟨h, ?_⟩
  rw [show b - 1 = (b - 2) + 1 by omega, iter_succ', h _ (by omega), show b - 2 + 2 = b by omega]
  have := revAdd_pow b hb 1; simpa using this

theorem revAdd_reaches_two (b : Nat) (hb : 2 ≤ b) :
    ∀ n x, 1 ≤ x → x < b ^ (n + 1) → Reach (revAdd b) x 2 := by
  have hb0 : 0 < b := by omega
  intro n; induction n with
  | zero =>
    intro x h1 h; simp at h
    -- one digit: climb to b, then 2
    have up : ∀ j, x + j ≤ b → iter (revAdd b) j x = x + j := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ih => intro h; rw [iter_succ', ih (by omega), revAdd_small b _ hb (by omega) (by omega)]; omega
    refine ⟨(b - x) + 1, ?_⟩
    rw [iter_succ', up _ (by omega), show x + (b - x) = b by omega]
    have := revAdd_pow b hb 1; simpa using this
  | succ n ih =>
    have hP : 0 < b ^ n := Nat.pow_pos hb0
    have hle : ∀ y, 1 ≤ y → y ≤ b ^ (n + 1) → Reach (revAdd b) y 2 := by
      intro y h1 h2
      by_cases h : y < b ^ (n + 1)
      · exact ih y h1 h
      · have : y = b ^ (n + 1) := by omega
        subst this; exact ⟨1, revAdd_pow b hb _⟩
    -- a number ending in 0 loses a digit
    have hz : ∀ y, 1 ≤ y → y ≤ b ^ (n + 2) → y % b = 0 → Reach (revAdd b) y 2 := by
      intro y h1 h2 h3
      by_cases h : y < b ^ (n + 1)
      · exact ih y h1 h
      by_cases h' : y < b ^ (n + 2)
      · have e : revAdd b y ≤ b ^ (n + 1) := by
          unfold revAdd; rw [len_eq b hb (n + 1) y (by omega) h', rev, h3]
          have := rev_lt b hb0 (n + 1) (y / b); omega
        exact Reach.trans ⟨1, rfl⟩ (hle (revAdd b y) (Nat.succ_pos _) e)
      · have : y = b ^ (n + 2) := by omega
        subst this; exact ⟨1, revAdd_pow b hb _⟩
    have hN : b * b ^ n * b = b ^ (n + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm b]
    -- the step on (a,m,c) with a ≥ 1
    have hD : ∀ a m c, 1 ≤ a → a < b → m < b ^ n → c < b →
        revAdd b (enc b (b ^ n) a m c) = enc b (b ^ n) c (rev b n m) a + 1 := by
      intro a m c h1 h2 h3 h4
      have hlt := enc_lt h2 h3 h4
      have hge : b ^ (n + 1) ≤ enc b (b ^ n) a m c := by
        have h5 : 1 * b ^ n ≤ a * b ^ n := Nat.mul_le_mul_right _ h1
        have h6 : b ^ n * b ≤ (a * b ^ n + m) * b := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.pow_succ]; unfold enc; omega
      unfold revAdd
      rw [len_eq b hb (n + 1) _ hge (by rw [← hN]; exact hlt), rev_wrap b n _ hb0 hlt, wrap_enc _ h3 h4]
    -- if the first digit is b-1, the next number ends in 0
    have hlast : ∀ m c, m < b ^ n → c < b → Reach (revAdd b) (enc b (b ^ n) (b - 1) m c) 2 := by
      intro m c h3 h4
      have e := hD (b - 1) m c (by omega) (by omega) h3 h4
      have hlt := enc_lt (B := b) h4 (rev_lt b hb0 n m) (show b - 1 < b by omega)
      refine Reach.trans ⟨1, e⟩ (hz _ (by omega) (by omega) ?_)
      unfold enc
      rw [Nat.add_assoc, show b - 1 + 1 = b by omega, Nat.add_mod_right, Nat.mul_mod_left]
    have main : ∀ d a m c, a + d + 1 = b → 1 ≤ a → m < b ^ n → c < b →
        Reach (revAdd b) (enc b (b ^ n) a m c) 2 := by
      intro d; induction d with
      | zero => intro a m c h1 _ h3 h4; rw [show a = b - 1 by omega]; exact hlast m c h3 h4
      | succ d ihd =>
        intro a m c h1 h2 h3 h4
        by_cases hc : c = 0
        · have hlt := enc_lt (B := b) (show a < b by omega) h3 h4
          have h5 : 0 < (a * b ^ n + m) * b := Nat.mul_pos (by
            have := Nat.mul_pos h2 hP; omega) hb0
          exact hz _ (by unfold enc; omega) (by omega) (by rw [dec_c h4]; exact hc)
        · have e := hD a m c h2 (by omega) h3 h4
          have e : revAdd b (enc b (b ^ n) a m c) = enc b (b ^ n) c (rev b n m) (a + 1) := e
          refine Reach.trans ⟨1, e⟩ ?_
          have hr := rev_lt b hb0 n m
          by_cases hc' : c + 1 = b
          · rw [show c = b - 1 by omega]; exact hlast _ _ hr (by omega)
          · have e2 : revAdd b (enc b (b ^ n) c (rev b n m) (a + 1)) = enc b (b ^ n) (a + 1) (rev b n (rev b n m)) (c + 1) :=
              hD c _ (a + 1) (by omega) h4 hr (by omega)
            exact Reach.trans ⟨1, e2⟩ (ihd _ _ _ (by omega) (by omega) (rev_lt b hb0 n _) (by omega))
    intro x h1 h2
    by_cases h : x < b ^ (n + 1)
    · exact ih x h1 h
    obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hb0 hP (show x < b * b ^ n * b by rw [hN]; exact h2)
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        have : (m + 1) * b ≤ b ^ n * b := Nat.mul_le_mul_right _ hm
        rw [Nat.succ_mul] at this; rw [Nat.pow_succ] at h
        unfold enc at h; simp only [Nat.zero_mul, Nat.zero_add] at h; omega
      · exact h0
    exact main (b - 1 - a) a m c (by omega) ha1 hm hc

/-- COROLLARY (OEIS A118511, A118510 in base 10): every start x ≥ 1 falls into the cycle 2,3,...,b. -/
theorem dropped_zeros (b : Nat) (hb : 2 ≤ b) (x : Nat) (hx : 1 ≤ x) : ∃ t, iter (revAdd b) t x = 2 :=
  revAdd_reaches_two b hb x x hx (Nat.lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))

end ReverseAddOne
