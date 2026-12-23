import Reverse.Proof
import Reverse.LongestDefs
/-! The longest walk with leading zeros dropped: the proof. -/
namespace ReverseAddOne

theorem enters_unique' {b x s t : Nat} (h : Enters b x s) (k : Enters b x t) : s = t := by
  rcases Nat.lt_trichotomy s t with h' | h' | h'
  · exact absurd h.1 (k.2 s h')
  · exact h'
  · exact absurd k.1 (h.2 t h')

theorem longest_add_two (b n : Nat) (hn : 1 ≤ n) : longest b (n + 2) = longest b n + 2 * (b - 1) := by
  unfold longest
  have e : (n + 2) % 2 = n % 2 := by omega
  rw [e]
  split
  · rw [Nat.mul_add]; omega
  · rw [show n + 2 - 1 = (n - 1) + 2 by omega, Nat.mul_add]; omega

theorem longest_one (b : Nat) : longest b 1 = 1 := by simp [longest]
theorem longest_two (b : Nat) : longest b 2 = 2 * (b - 1) := by simp [longest]; omega
theorem longest_three (b : Nat) : longest b 3 = 2 * (b - 1) + 1 := by simp [longest]; omega

theorem longest_lt (b : Nat) (hb : 2 ≤ b) : ∀ n, 1 ≤ n → longest b n < longest b (n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; rw [longest_one, longest_two]; omega
    by_cases h2 : n = 2
    · subst h2; rw [longest_two, longest_three]; omega
    · have := ih (n - 2) (by omega) (by omega)
      have e1 := longest_add_two b (n - 2) (by omega)
      have e2 := longest_add_two b (n - 2 + 1) (by omega)
      rw [show n - 2 + 2 = n by omega] at e1
      rw [show n - 2 + 1 + 2 = n + 1 by omega] at e2
      omega

/-! ### One step on a number with at least two digits -/

theorem size_eq (b n : Nat) : b * b ^ n * b = b ^ (n + 2) := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm b]

theorem revAdd_enc (b : Nat) (hb : 2 ≤ b) (n a m c : Nat) (h1 : 1 ≤ a) (h2 : a < b) (h3 : m < b ^ n) (h4 : c < b) :
    revAdd b (enc b (b ^ n) a m c) = enc b (b ^ n) c (rev b n m) a + 1 := by
  have hb0 : 0 < b := by omega
  have hlt := enc_lt h2 h3 h4
  have hge : b ^ (n + 1) ≤ enc b (b ^ n) a m c := by
    have h5 : 1 * b ^ n ≤ a * b ^ n := Nat.mul_le_mul_right _ h1
    have h6 : b ^ n * b ≤ (a * b ^ n + m) * b := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_succ]; unfold enc; omega
  unfold revAdd
  rw [len_eq b hb (n + 1) _ hge (by rw [← size_eq]; exact hlt), rev_wrap b n _ hb0 hlt, wrap_enc _ h3 h4]

/-- A last digit 0 changes nothing. -/
theorem revAdd_mul (b : Nat) (hb : 2 ≤ b) (z : Nat) (hz : 1 ≤ z) : revAdd b (b * z) = revAdd b z := by
  have hb0 : 0 < b := by omega
  have e : len b (b * z) = len b z + 1 := by
    have h : b ≤ b * z := Nat.le_mul_of_pos_right b hz
    rw [len, dite_eq_left ⟨hb, h⟩, Nat.mul_div_cancel_left z hb0]
  unfold revAdd
  rw [e, rev, Nat.mul_mod_right, Nat.mul_div_cancel_left z hb0]; omega

/-! ### Upper bound -/

/-- The walk meets the cycle at some time between 1 and t. -/
def Within (b x t : Nat) : Prop := ∃ s, 1 ≤ s ∧ s ≤ t ∧ OnCycle b (iter (revAdd b) s x)

theorem Within.mono {b x s t : Nat} (h : Within b x s) (k : s ≤ t) : Within b x t := by
  obtain ⟨u, h1, h2, h3⟩ := h; exact ⟨u, h1, by omega, h3⟩

theorem Within.after {b x y s t : Nat} (e : iter (revAdd b) s x = y) (h : Within b y t) : Within b x (s + t) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨s + u, by omega, by omega, by rw [iter_add, e]; exact h3⟩

theorem Within.mul {b z t : Nat} (hb : 2 ≤ b) (hz : 1 ≤ z) (h : Within b z t) : Within b (b * z) t := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨u, h1, h2, ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have e : iter (revAdd b) (v + 1) (b * z) = iter (revAdd b) (v + 1) z := by
    show iter (revAdd b) v (revAdd b (b * z)) = iter (revAdd b) v (revAdd b z)
    rw [revAdd_mul b hb z hz]
  rw [e]; exact h3

theorem within_pow (b : Nat) (hb : 2 ≤ b) (j : Nat) : Within b (b ^ j) 1 :=
  ⟨1, by omega, by omega, by
    show OnCycle b (revAdd b (b ^ j))
    rw [revAdd_pow b hb]; exact ⟨by omega, hb⟩⟩

/-- One phase: from (a, m, c) to the next number that ends in 0. -/
theorem phase (b : Nat) (hb : 2 ≤ b) (n : Nat) : ∀ d a m c, a + d + 1 = b → 1 ≤ a → m < b ^ n → 1 ≤ c → c < b →
    ∃ s z e, iter (revAdd b) s (enc b (b ^ n) a m c) = b * z ∧ s ≤ 2 * d + 1 ∧ 1 ≤ e ∧ e < b ∧
      e * b ^ n ≤ z ∧ z ≤ b * b ^ n ∧ (s + 2 * (b - 1 - e) + 1 + 2 * a ≤ 2 * b ∨ s + 2 * (b - 1 - e) + 1 + 2 * c ≤ 2 * b) := by
  have hb0 : 0 < b := by omega
  -- the last step of a phase
  have last : ∀ m c, m < b ^ n → 1 ≤ c → c < b → ∃ z, revAdd b (enc b (b ^ n) (b - 1) m c) = b * z ∧
      c * b ^ n ≤ z ∧ z ≤ b * b ^ n := by
    intro m c h3 h4 h5
    have hr := rev_lt b hb0 n m
    refine ⟨c * b ^ n + rev b n m + 1, ?_, by omega, ?_⟩
    · rw [revAdd_enc b hb n _ m c (by omega) (by omega) h3 h5]
      unfold enc; rw [Nat.mul_add b, Nat.mul_comm b]; omega
    · have : (c + 1) * b ^ n ≤ b * b ^ n := Nat.mul_le_mul_right _ h5
      rw [Nat.succ_mul] at this; omega
  intro d
  induction d with
  | zero =>
    intro a m c h1 h2 h3 h4 h5
    obtain ⟨z, e1, e2, e3⟩ := last m c h3 h4 h5
    have ha : a = b - 1 := by omega
    subst ha
    exact ⟨1, z, c, e1, by omega, h4, h5, e2, e3, by omega⟩
  | succ d ih =>
    intro a m c h1 h2 h3 h4 h5
    have hr := rev_lt b hb0 n m
    have s1 := revAdd_enc b hb n a m c h2 (by omega) h3 h5
    have s1 : revAdd b (enc b (b ^ n) a m c) = enc b (b ^ n) c (rev b n m) (a + 1) := s1
    by_cases hc : c + 1 = b
    · obtain ⟨z, e1, e2, e3⟩ := last (rev b n m) (a + 1) hr (by omega) (by omega)
      refine ⟨2, z, a + 1, ?_, by omega, by omega, by omega, e2, e3, by omega⟩
      show revAdd b (revAdd b (enc b (b ^ n) a m c)) = b * z
      rw [s1, show c = b - 1 by omega]; exact e1
    · have s2 : revAdd b (enc b (b ^ n) c (rev b n m) (a + 1)) = enc b (b ^ n) (a + 1) (rev b n (rev b n m)) (c + 1) :=
        revAdd_enc b hb n c _ (a + 1) h4 h5 hr (by omega)
      obtain ⟨s, z, e, e1, e2, e3, e4, e5, e6, e7⟩ :=
        ih (a + 1) (rev b n (rev b n m)) (c + 1) (by omega) (by omega) (rev_lt b hb0 n _) (by omega) (by omega)
      refine ⟨s + 2, z, e, ?_, by omega, e3, e4, e5, e6, by omega⟩
      show iter (revAdd b) s (revAdd b (revAdd b (enc b (b ^ n) a m c))) = b * z
      rw [s1, s2]; exact e1

/-- A number with n+2 digits, taken apart. -/
theorem split_digits (b : Nat) (hb : 2 ≤ b) (n x : Nat) (h1 : b ^ (n + 1) ≤ x) (h2 : x < b ^ (n + 2)) (h3 : x % b ≠ 0) :
    ∃ a m c, 1 ≤ a ∧ a < b ∧ m < b ^ n ∧ 1 ≤ c ∧ c < b ∧ x = enc b (b ^ n) a m c := by
  have hb0 : 0 < b := by omega
  obtain ⟨a, m, c, ha, hm, hc, rfl⟩ := exists_enc hb0 (Nat.pow_pos hb0) (show x < b * b ^ n * b by rw [size_eq]; exact h2)
  rw [dec_c hc] at h3
  refine ⟨a, m, c, ?_, ha, hm, by omega, hc, rfl⟩
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    have : (m + 1) * b ≤ b ^ n * b := Nat.mul_le_mul_right _ hm
    rw [Nat.succ_mul] at this; rw [Nat.pow_succ] at h1
    unfold enc at h1; simp only [Nat.zero_mul, Nat.zero_add] at h1; omega
  · exact h0

theorem tens (b : Nat) (hb : 2 ≤ b) (n x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ b ^ (n + 1)) (h3 : x % b = 0) :
    ∃ z, 1 ≤ z ∧ z ≤ b ^ n ∧ x = b * z := by
  have e : b * (x / b) = x := by have := Nat.div_add_mod x b; omega
  refine ⟨x / b, ?_, ?_, e.symm⟩
  · rcases Nat.eq_zero_or_pos (x / b) with h | h
    · rw [h] at e; omega
    · exact h
  · rw [Nat.pow_succ, Nat.mul_comm] at h2
    apply Nat.le_of_mul_le_mul_left (c := b) _ (by omega)
    rw [e]; exact h2

/-- One digit more costs at most 2b-3 steps. -/
theorem one_more (b : Nat) (hb : 2 ≤ b) (n w : Nat) (hn : 1 ≤ n) (hw : 1 ≤ w)
    (H : ∀ x, 1 ≤ x → x ≤ b ^ n → Within b x w) : ∀ x, 1 ≤ x → x ≤ b ^ (n + 1) → Within b x (2 * b - 3 + w) := by
  intro x h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases h : x ≤ b ^ (k + 1)
  · exact (H x h1 h).mono (by omega)
  by_cases h' : x = b ^ (k + 2)
  · subst h'; exact (within_pow b hb _).mono (by omega)
  by_cases h3 : x % b = 0
  · obtain ⟨z, z1, z2, rfl⟩ := tens b hb (k + 1) x h1 h2 h3
    exact (Within.mul hb z1 (H z z1 z2)).mono (by omega)
  have h2 : x ≤ b ^ (k + 2) := h2
  obtain ⟨a, m, c, a1, a2, m1, c1, c2, rfl⟩ := split_digits b hb k x (by omega) (by omega) h3
  obtain ⟨s, z, e, e1, e2, e3, e4, e5, e6, e7⟩ := phase b hb k (b - 1 - a) a m c (by omega) a1 m1 c1 c2
  have hP : 0 < b ^ k := Nat.pow_pos (by omega)
  have z1 : 1 ≤ z := Nat.le_trans (Nat.mul_pos e3 hP) e5
  have z2 : z ≤ b ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; exact e6
  exact (Within.after e1 (Within.mul hb z1 (H z z1 z2))).mono (by omega)

/-- Two digits more cost at most 2b-2 steps. -/
theorem two_more (b : Nat) (hb : 2 ≤ b) (n w : Nat) (hn : 1 ≤ n) (hw : 1 ≤ w)
    (H : ∀ x, 1 ≤ x → x ≤ b ^ n → Within b x w) : ∀ x, 1 ≤ x → x ≤ b ^ (n + 2) → Within b x (w + 2 * (b - 1)) := by
  intro x h1 h2
  have Q := one_more b hb n w hn hw H
  by_cases h : x ≤ b ^ (n + 1)
  · exact (Q x h1 h).mono (by omega)
  by_cases h' : x = b ^ (n + 2)
  · subst h'; exact (within_pow b hb _).mono (by omega)
  by_cases h3 : x % b = 0
  · obtain ⟨z, z1, z2, rfl⟩ := tens b hb (n + 1) x h1 h2 h3
    exact (Within.mul hb z1 (Q z z1 z2)).mono (by omega)
  obtain ⟨a, m, c, a1, a2, m1, c1, c2, rfl⟩ := split_digits b hb n x (by omega) (by omega) h3
  obtain ⟨s, z, e, e1, e2, e3, e4, e5, e6, e7⟩ := phase b hb n (b - 1 - a) a m c (by omega) a1 m1 c1 c2
  have hP : 0 < b ^ n := Nat.pow_pos (by omega)
  have z1 : 1 ≤ z := Nat.le_trans (Nat.mul_pos e3 hP) e5
  have z2 : z ≤ b ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; exact e6
  by_cases y1 : z = b ^ (n + 1)
  · subst y1
    exact (Within.after e1 (Within.mul hb z1 (within_pow b hb _))).mono (by omega)
  by_cases y2 : z % b = 0
  · obtain ⟨y, u1, u2, rfl⟩ := tens b hb n z z1 z2 y2
    exact (Within.after e1 (Within.mul hb z1 (Within.mul hb u1 (H y u1 u2)))).mono (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have z3 : b ^ (k + 1) ≤ z := Nat.le_trans (by have := Nat.mul_le_mul_right (b ^ (k + 1)) e3; omega) e5
  have z4 : z < b ^ (k + 2) := Nat.lt_of_le_of_ne z2 y1
  obtain ⟨a', m', c', p1, p2, p3, p4, p5, rfl⟩ := split_digits b hb k z z3 z4 y2
  -- the first digit of z is at least e
  have he : e ≤ a' := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := b ^ (k + 1))
    refine Nat.lt_of_le_of_lt e5 ?_
    show enc b (b ^ k) a' m' c' < (a' + 1) * b ^ (k + 1)
    have q0 : a' * b ^ k + m' + 1 ≤ (a' + 1) * b ^ k := by rw [Nat.add_mul a' 1, Nat.one_mul]; omega
    have q1 : (a' * b ^ k + m' + 1) * b ≤ ((a' + 1) * b ^ k) * b := Nat.mul_le_mul_right _ q0
    rw [Nat.add_mul _ 1 b, Nat.one_mul] at q1
    rw [Nat.pow_succ, ← Nat.mul_assoc]; unfold enc; omega
  obtain ⟨s', y, e', f1, f2, f3, f4, f5, f6, f7⟩ := phase b hb k (b - 1 - a') a' m' c' (by omega) p1 p3 p4 p5
  have hP' : 0 < b ^ k := Nat.pow_pos (by omega)
  have y1' : 1 ≤ y := Nat.le_trans (Nat.mul_pos f3 hP') f5
  have y2' : y ≤ b ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]; exact f6
  exact (Within.after e1 (Within.mul hb z1 (Within.after f1 (Within.mul hb y1' (H y y1' y2'))))).mono (by omega)

theorem upper (b : Nat) (hb : 2 ≤ b) : ∀ n, 1 ≤ n → ∀ x, 1 ≤ x → x ≤ b ^ n → Within b x (longest b n) := by
  have one : ∀ x, 1 ≤ x → x ≤ b ^ 1 → Within b x 1 := by
    intro x h1 h2
    rw [Nat.pow_one] at h2
    by_cases h : x = b
    · subst h; have := within_pow x hb 1; rw [Nat.pow_one] at this; exact this
    · refine ⟨1, by omega, by omega, ?_⟩
      show OnCycle b (revAdd b x)
      rw [revAdd_small b x hb h1 (by omega)]; exact ⟨by omega, by omega⟩
  have pos : ∀ n, 1 ≤ n → 1 ≤ longest b n := by
    intro n hn; unfold longest; split
    · exact Nat.mul_pos (by omega) hn
    · omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; rw [longest_one]; exact one
    by_cases h2 : n = 2
    · subst h2; rw [longest_two]; intro x a c
      exact (one_more b hb 1 1 (by omega) (by omega) one x a c).mono (by omega)
    · have e := longest_add_two b (n - 2) (by omega)
      have := two_more b hb (n - 2) _ (by omega) (pos (n - 2) (by omega)) (ih (n - 2) (by omega) (by omega))
      rw [← e, show n - 2 + 2 = n by omega] at this; exact this

theorem enters_of_within {b x t : Nat} (h : Within b x t) : ∃ s, s ≤ t ∧ Enters b x s := by
  obtain ⟨u, _, h2, h3⟩ := h
  obtain ⟨m, hm, hmin⟩ := least (fun s => OnCycle b (iter (revAdd b) s x)) u h3
  refine ⟨m, ?_, hm, hmin⟩
  rcases Nat.lt_or_ge u m with h | h
  · exact absurd h3 (hmin u h)
  · omega

/-! ### The longest walk is reached -/

theorem Enters.prev {b x y t : Nat} (hx : ¬ OnCycle b x) (e : revAdd b x = y) (h : Enters b y t) : Enters b x (t + 1) := by
  subst e
  refine ⟨h.1, fun s hs => ?_⟩
  cases s with
  | zero => exact hx
  | succ s => exact h.2 s (by omega)

theorem enc_zero (B M a c : Nat) : enc B M a 0 c = a * M * B + c := by simp only [enc, Nat.add_zero]

theorem rev_zero (b : Nat) : ∀ n, rev b n 0 = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [rev, Nat.zero_mod, Nat.zero_div, ih, Nat.zero_mul]

/-- From (a, 0...0, a) up to (b-1, 0...01, 0). -/
theorem climb_pal (b : Nat) (hb : 2 ≤ b) (n t : Nat) (H : Enters b (b * ((b - 1) * b ^ n + 1)) t) :
    ∀ d a, a + d + 1 = b → 1 ≤ a → Enters b (enc b (b ^ n) a 0 a) (t + 2 * d + 1) := by
  have hP : 0 < b ^ n := Nat.pow_pos (by omega)
  have r0 : rev b n 0 = 0 := rev_zero b n
  have big : ∀ a c, 1 ≤ a → 1 ≤ c → ¬ OnCycle b (enc b (b ^ n) a 0 c) := by
    intro a c h1 h2 h
    have h3 : 1 ≤ a * b ^ n := Nat.mul_pos h1 hP
    have h4 : 1 * b ≤ (a * b ^ n + 0) * b := Nat.mul_le_mul_right _ (by omega)
    have := h.2; unfold enc at this; omega
  intro d
  induction d with
  | zero =>
    intro a h1 h2
    refine Enters.prev (big a a h2 h2) ?_ H
    rw [revAdd_enc b hb n a 0 a h2 (by omega) hP (by omega), r0]
    have ha : a = b - 1 := by omega
    subst ha
    rw [enc_zero, Nat.mul_add b, Nat.mul_comm b]; omega
  | succ d ih =>
    intro a h1 h2
    have h := ih (a + 1) (by omega) (by omega)
    have s1 := revAdd_enc b hb n a 0 a h2 (by omega) hP (by omega)
    have s2 := revAdd_enc b hb n a 0 (a + 1) h2 (by omega) hP (by omega)
    rw [r0] at s1 s2
    have s1 : revAdd b (enc b (b ^ n) a 0 a) = enc b (b ^ n) a 0 (a + 1) := s1
    have s2 : revAdd b (enc b (b ^ n) a 0 (a + 1)) = enc b (b ^ n) (a + 1) 0 (a + 1) := s2
    exact Enters.prev (big _ _ h2 h2) s1 (Enters.prev (big _ _ h2 (by omega)) s2 h)

theorem start_enc (b n : Nat) : b ^ (n + 1) + 1 = enc b (b ^ n) 1 0 1 := by
  rw [enc_zero, Nat.pow_succ, Nat.one_mul]

theorem attained (b : Nat) (hb : 2 ≤ b) : ∀ n, 2 ≤ n → Enters b (b ^ (n - 1) + 1) (longest b n) := by
  have two_in : OnCycle b 2 := ⟨by omega, hb⟩
  have at0 : ∀ y, OnCycle b y → Enters b y 0 := fun y h => ⟨h, fun s hs => by omega⟩
  have far : ∀ z, 2 ≤ z → ¬ OnCycle b (b * z) := by
    intro z hz h
    have := Nat.mul_le_mul_left b hz
    have := h.2; omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    show Enters b (b ^ (k + 1) + 1) _
    rw [start_enc]
    have hP : 0 < b ^ k := Nat.pow_pos (by omega)
    have fin : ∀ t, Enters b (b * ((b - 1) * b ^ k + 1)) t → longest b (k + 2) = t + 2 * (b - 2) + 1 →
        Enters b (enc b (b ^ k) 1 0 1) (longest b (k + 2)) := by
      intro t h e
      rw [e]; exact climb_pal b hb k t h (b - 2) 1 (by omega) (by omega)
    have zz : 2 ≤ (b - 1) * b ^ k + 1 := by have := Nat.mul_pos (show 0 < b - 1 by omega) hP; omega
    cases k with
    | zero =>
      refine fin 1 ?_ (by rw [longest_two]; omega)
      refine Enters.prev (far _ zz) ?_ (at0 2 two_in)
      rw [Nat.pow_zero, Nat.mul_one, show b - 1 + 1 = b by omega]
      have := revAdd_pow b hb 2; rw [Nat.pow_two] at this; exact this
    | succ k =>
      have hP' : 0 < b ^ k := Nat.pow_pos (by omega)
      have r0 : rev b k 0 = 0 := rev_zero b k
      have e : (b - 1) * b ^ (k + 1) + 1 = enc b (b ^ k) (b - 1) 0 1 := by
        rw [enc_zero, Nat.pow_succ, ← Nat.mul_assoc]
      have step : revAdd b (b * ((b - 1) * b ^ (k + 1) + 1)) = b * (b ^ k + 1) := by
        rw [revAdd_mul b hb _ (by omega), e, revAdd_enc b hb k _ 0 1 (by omega) (by omega) hP' (by omega), r0]
        rw [enc_zero, Nat.mul_add b, Nat.mul_comm b, Nat.one_mul]; omega
      cases k with
      | zero =>
        refine fin 2 ?_ (by rw [longest_three]; omega)
        refine Enters.prev (far _ zz) step ?_
        refine Enters.prev (far _ (by omega)) rfl (at0 _ ?_)
        rw [Nat.pow_zero, revAdd_mul b hb _ (by omega)]
        show OnCycle b (revAdd b 2)
        by_cases h : b = 2
        · subst h; have := revAdd_pow 2 (by omega) 1; rw [Nat.pow_one] at this; rw [this]; exact two_in
        · rw [revAdd_small b 2 hb (by omega) (by omega)]; exact ⟨by omega, by omega⟩
      | succ k =>
        have h := ih (k + 2) (by omega) (by omega)
        have h : Enters b (b ^ (k + 1) + 1) (longest b (k + 2)) := h
        have e2 : longest b (k + 1 + 1 + 2) = longest b (k + 2) + 2 * (b - 1) := longest_add_two b (k + 2) (by omega)
        refine fin (longest b (k + 2) + 1) ?_ (by omega)
        refine Enters.prev (far _ zz) step ?_
        -- b * p and p have the same next number, and neither is on the cycle
        have big : ¬ OnCycle b (b ^ (k + 1) + 1) := by
          intro h
          have h1 := h.2
          have h2 := Nat.mul_le_mul_right b (show 1 ≤ b ^ k from Nat.pow_pos (by omega))
          rw [Nat.pow_succ] at h1; omega
        generalize longest b (k + 2) = t at h
        cases t with
        | zero => exact absurd h.1 big
        | succ t =>
          refine Enters.prev (far _ (by omega)) (revAdd_mul b hb _ (by omega)) ⟨h.1, fun s hs => h.2 (s + 1) (by omega)⟩

end ReverseAddOne
