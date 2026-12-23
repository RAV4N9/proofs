import Reverse.Proof
/-!
# The other half: an odd middle radix never gives one single cycle

With `N` words let `A x = -x mod N` and `C x = N - 1 - r x`. Both are involutions and the walk is `f = A ∘ C`.
On one single cycle such a pair has two fixed points in all. Here `A` fixes 0 and `C` fixes at least two words, so
there is more than one cycle. Below this is said with iterates only.
-/
namespace ReverseAddOne

section
variable {N : Nat} {f : Nat → Nat}

theorem SingleCycle.dvd (h : SingleCycle N f) {x k : Nat} (hx : x < N) (hk : iter f k x = x) : k % N = 0 := by
  have hN : 0 < N := by omega
  have mult : ∀ q, iter f (q * N) x = x := by
    intro q; induction q with
    | zero => simp [iter]
    | succ q ih => rw [Nat.succ_mul, iter_add, ih, (h x hx).1]
  have e : iter f (k / N * N + k % N) x = x := by rw [Nat.div_add_mod' k N]; exact hk
  rw [iter_add, mult] at e
  obtain ⟨t, _, ht⟩ := (h x hx).2 x hx
  rw [ht _ ⟨Nat.mod_lt _ hN, e⟩, ht 0 ⟨hN, rfl⟩]

theorem iter_lt (hf : ∀ x, x < N → f x < N) : ∀ t x, x < N → iter f t x < N := by
  intro t; induction t with
  | zero => intro x hx; exact hx
  | succ t ih => intro x hx; exact ih _ (hf x hx)

/-- A map `g` with `f g f = g` turns the walk round. -/
theorem turned {g : Nat → Nat} (hf : ∀ x, x < N → f x < N) (hg : ∀ x, x < N → f (g (f x)) = g x) :
    ∀ t x, x < N → iter f t (g (iter f t x)) = g x := by
  intro t; induction t with
  | zero => intro x _; rfl
  | succ t ih =>
    intro x hx
    rw [iter_succ' f t x]
    show iter f t (f (g (f (iter f t x)))) = g x
    rw [hg _ (iter_lt hf t x hx)]; exact ih x hx
end

/-- What is used of a reversal: it is an involution that respects complements, and some word is its own reversed
complement. -/
structure Mirror (M : Nat) (r : Nat → Nat) : Prop where
  lt : ∀ m, m < M → r m < M
  invol : ∀ m, m < M → r (r m) = m
  comp : ∀ m m', m + m' + 1 = M → r m + r m' + 1 = M
  fix : ∃ m, m < M ∧ m + r m + 1 = M

theorem not_single {N : Nat} {r : Nat → Nat} (G : Mirror N r) {x y : Nat} (hx : x < N) (hy : y < N)
    (hxy : x ≠ y) (fx : x + r x + 1 = N) (fy : y + r y + 1 = N) : ¬ SingleCycle N (radd N r) := by
  intro h
  have hN : 0 < N := by omega
  let C : Nat → Nat := fun x => N - 1 - r x
  let A : Nat → Nat := fun x => (N - x) % N
  have hf : ∀ x, x < N → radd N r x < N := fun x _ => Nat.mod_lt _ hN
  have fC : ∀ x, x < N → radd N r (C x) = A x := by
    intro x hx
    have h1 := G.lt x hx
    have h2 := G.comp (r x) (N - 1 - r x) (by omega)
    rw [G.invol x hx] at h2
    show (r (N - 1 - r x) + 1) % N = (N - x) % N
    rw [show r (N - 1 - r x) + 1 = N - x by omega]
  have Af : ∀ x, x < N → A (radd N r x) = C x := by
    intro x hx
    have h1 := G.lt x hx
    show (N - (r x + 1) % N) % N = N - 1 - r x
    by_cases h2 : r x + 1 < N
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show r x + 1 = N by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
  have tC := turned (g := C) hf fun x hx => by rw [fC _ (hf x hx), Af x hx]
  have tA := turned (g := A) hf fun x hx => by rw [Af x hx, fC x hx]
  have Cx : C x = x := by show N - 1 - r x = x; omega
  have Cy : C y = y := by show N - 1 - r y = y; omega
  -- from `x` to `y` takes half a turn, so `N` is even
  obtain ⟨t, ⟨ht, et⟩, _⟩ := (h x hx).2 y hy
  have e1 := tC t x hx
  rw [et, Cy, Cx, ← et, ← iter_add] at e1
  have d1 := h.dvd hx e1
  have t0 : t ≠ 0 := by rintro rfl; exact hxy et
  have hNt : t + t = N := by
    rcases Nat.lt_or_ge (t + t) N with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at d1; omega
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at d1; omega
  -- from `x` to 0 takes half a turn and a half step, so `N` is odd
  obtain ⟨s, ⟨_, es⟩, _⟩ := (h x hx).2 0 hN
  have e2 := tA s x hx
  have A0 : A 0 = 0 := by show (N - 0) % N = 0; simp
  rw [es, A0, ← fC x hx, Cx, ← es, ← iter_add] at e2
  have e3 : iter (radd N r) (s + s + (N - 1)) x = x := by
    rw [iter_add, e2]
    have := (h x hx).1
    rw [show N = (N - 1) + 1 by omega] at this
    rw [show N - 1 + 1 = N by omega] at this
    show iter (radd N r) (N - 1 + 1) x = x
    rw [show N - 1 + 1 = N by omega]; exact this
  have d2 := h.dvd hx e3
  have d3 := Nat.div_add_mod (s + s + (N - 1)) N
  rw [d2] at d3
  generalize (s + s + (N - 1)) / N = q at d3
  rw [← hNt, Nat.add_mul] at d3
  omega

theorem enc_comp {B M a m c a' m' c' : Nat} (ha : a + a' + 1 = B) (hm : m + m' + 1 = M) (hc : c + c' + 1 = B) :
    enc B M a m c + enc B M a' m' c' + 1 = B * M * B := by
  have h1 : (a * M + m) + (a' * M + m') + 1 = B * M := by
    rw [← ha, Nat.add_mul, Nat.add_mul]; omega
  unfold enc
  generalize a * M + m = X at h1 ⊢
  generalize a' * M + m' = Y at h1 ⊢
  rw [← h1, Nat.add_mul, Nat.add_mul]; omega

/-- The words `(a, m, B-1-a)`, for a middle word `m` that is its own reversed complement. -/
theorem fix_wrap {B M : Nat} {r : Nat → Nat} {a m : Nat} (ha : a < B) (hm : m < M) (h : m + r m + 1 = M) :
    enc B M a m (B - 1 - a) + wrap B M r (enc B M a m (B - 1 - a)) + 1 = B * M * B := by
  rw [wrap_enc r hm (by omega)]
  exact enc_comp (by omega) h (by omega)

theorem Mirror.wrap {B M : Nat} {r : Nat → Nat} (hB : 0 < B) (G : Mirror M r) :
    Mirror (B * M * B) (wrap B M r) := by
  obtain ⟨m0, hm0, h0⟩ := G.fix
  have hM : 0 < M := by omega
  refine ⟨?_, ?_, ?_, enc B M 0 m0 (B - 1 - 0), enc_lt hB hm0 (by omega), fix_wrap hB hm0 h0⟩
  · intro x hx
    obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hB hM hx
    rw [wrap_enc r hm hc]; exact enc_lt hc (G.lt m hm) ha
  · intro x hx
    obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hB hM hx
    rw [wrap_enc r hm hc, wrap_enc r (G.lt m hm) ha, G.invol m hm]
  · intro x x' hx
    obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hB hM (show x < B * M * B by omega)
    have h1 := enc_comp (B := B) (M := M) (a := a) (m := m) (c := c) (a' := B - 1 - a) (m' := M - 1 - m)
      (c' := B - 1 - c) (by omega) (by omega) (by omega)
    obtain rfl : x' = enc B M (B - 1 - a) (M - 1 - m) (B - 1 - c) := by omega
    rw [wrap_enc r hm hc, wrap_enc r (by omega) (by omega)]
    exact enc_comp (by omega) (G.comp _ _ (by omega)) (by omega)

theorem mirror_mrev (b0 : Nat) (ho : b0 % 2 = 1) : ∀ bs : List Nat, (∀ B ∈ bs, 2 ≤ B) →
    Mirror (size b0 bs) (mrev b0 bs)
  | [], _ => ⟨fun _ h => h, fun _ _ => rfl, fun _ _ h => h, b0 / 2, by show b0 / 2 < b0; omega,
      by show b0 / 2 + b0 / 2 + 1 = b0; omega⟩
  | B :: bs, h => Mirror.wrap (by have := h B (by simp); omega) (mirror_mrev b0 ho bs fun B' h' => h B' (by simp [h']))

theorem mixed_odd (b0 : Nat) (ho : b0 % 2 = 1) (bs : List Nat) (hne : bs ≠ []) (hbs : ∀ B ∈ bs, 2 ≤ B) :
    ¬ SingleCycle (size b0 bs) (radd (size b0 bs) (mrev b0 bs)) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons B bs =>
    have hB : 2 ≤ B := hbs B (by simp)
    obtain ⟨m, hm, h⟩ := (mirror_mrev b0 ho bs fun B' h' => hbs B' (by simp [h'])).fix
    refine not_single (mirror_mrev b0 ho _ hbs) (x := enc B (size b0 bs) 0 m (B - 1 - 0))
      (y := enc B (size b0 bs) 1 m (B - 1 - 1)) (enc_lt (by omega) hm (by omega)) (enc_lt (by omega) hm (by omega))
      ?_ (fix_wrap (by omega) hm h) (fix_wrap (by omega) hm h)
    intro e
    have : enc B _ 0 m (B - 1 - 0) % B = enc B _ 1 m (B - 1 - 1) % B := congrArg (· % B) e
    rw [dec_c (by omega), dec_c (by omega)] at this
    omega

/-! ## Uniform base: `rev b n` is `mrev` for equal radices -/

theorem size_uniform (b e : Nat) : ∀ k, size (b ^ e) (List.replicate k b) = b ^ (2 * k + e)
  | 0 => by simp [size]
  | k+1 => by
    rw [List.replicate_succ, size, size_uniform b e k, show 2 * (k + 1) + e = 2 * k + e + 1 + 1 by omega,
      Nat.pow_succ, Nat.pow_succ, Nat.mul_comm b]

theorem rev_uniform (b e : Nat) (hb : 0 < b) (he : e ≤ 1) : ∀ k x, x < b ^ (2 * k + e) →
    rev b (2 * k + e) x = mrev (b ^ e) (List.replicate k b) x
  | 0, x, hx => by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · simp at hx; simp [rev, mrev, hx]
    · simp at hx; simp [rev, mrev, Nat.mod_eq_of_lt hx]
  | k+1, x, hx => by
    have e1 : 2 * (k + 1) + e = 2 * k + e + 2 := by omega
    have e2 : b * b ^ (2 * k + e) * b = b ^ (2 * k + e + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm b]
    rw [e1] at hx ⊢
    rw [rev_wrap b _ x hb (by rw [e2]; exact hx), List.replicate_succ]
    show wrap b _ _ x = wrap b (size (b ^ e) (List.replicate k b)) (mrev (b ^ e) (List.replicate k b)) x
    unfold wrap
    rw [size_uniform, rev_uniform b e hb he k _ (Nat.mod_lt _ (Nat.pow_pos hb))]

theorem SingleCycle.congr {N : Nat} {f g : Nat → Nat} (hf : ∀ x, x < N → f x < N) (h : ∀ x, x < N → f x = g x)
    (H : SingleCycle N f) : SingleCycle N g := by
  have e : ∀ t x, x < N → iter g t x = iter f t x := by
    intro t; induction t with
    | zero => intros; rfl
    | succ t ih => intro x hx; show iter g t (g x) = iter f t (f x); rw [← h x hx]; exact ih _ (hf x hx)
  intro x hx
  obtain ⟨h1, h2⟩ := H x hx
  refine ⟨by rw [e _ x hx]; exact h1, fun y hy => ?_⟩
  obtain ⟨t, ⟨ht, et⟩, hu⟩ := h2 y hy
  exact ⟨t, ⟨ht, by rw [e _ x hx]; exact et⟩, fun s ⟨hs, es⟩ => hu s ⟨hs, by rw [← e _ x hx]; exact es⟩⟩

theorem uniform_odd (b n : Nat) (hb : 2 ≤ b) (hn : 2 ≤ n) (h : ¬ (n % 2 = 1 ∧ b % 2 = 0)) :
    ¬ SingleCycle (b ^ n) (radd (b ^ n) (rev b n)) := by
  obtain ⟨k, e, he, rfl⟩ : ∃ k e, e ≤ 1 ∧ n = 2 * k + e := ⟨n / 2, n % 2, by omega, by omega⟩
  have ho : (b ^ e) % 2 = 1 := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · simp
    · simp; omega
  have hN : 0 < b ^ (2 * k + e) := Nat.pow_pos (by omega)
  have key := mixed_odd (b ^ e) ho (List.replicate k b) (by cases k with
    | zero => omega
    | succ k => simp [List.replicate_succ]) (by intro B hB; rw [(List.mem_replicate.1 hB).2]; exact hb)
  rw [size_uniform] at key
  intro H
  refine key (H.congr (fun x _ => Nat.mod_lt _ hN) fun x hx => ?_)
  unfold radd; rw [rev_uniform b e (by omega) he k x hx]

end ReverseAddOne
