import Deck.Steps

/-! ### Lengths of loops -/

/-- The same as LoopLength, said with multiples. -/
def Per (d : List Nat) (T : Nat) : Prop := 0 < T ∧ ∀ s, run s d = d ↔ T ∣ s

theorem per_of_loop {d T} (h : LoopLength d T) : Per d T := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, fun s => ⟨fun e => ?_, ?_⟩⟩
  · have hs := Nat.div_add_mod s T
    have hr : run (s % T) d = d := by
      have := run_add (T * (s / T)) (s % T) d
      rw [hs, e, run_mul h1] at this
      exact this.symm
    by_cases hz : s % T = 0
    · exact Nat.dvd_of_mod_eq_zero hz
    · exact absurd hr (h2 _ (by omega) (Nat.mod_lt _ h0))
  · rintro ⟨k, rfl⟩; exact run_mul h1 k

theorem loop_of_per {d T} (h : Per d T) : LoopLength d T := by
  refine ⟨h.1, (h.2 T).2 (Nat.dvd_refl T), fun s h1 h2 e => ?_⟩
  exact absurd (Nat.le_of_dvd h1 ((h.2 s).1 e)) (by omega)

theorem least {P : Nat → Prop} : ∀ n, P n → ∃ m, P m ∧ ∀ i, i < m → ¬ P i := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, h1, h2⟩ := h; exact ih i h1 h2
    · exact ⟨n, hn, fun i h1 h2 => h ⟨i, h1, h2⟩⟩

theorem exists_loop {d T} (h0 : 0 < T) (h : run T d = d) : ∃ T', LoopLength d T' := by
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := least (P := fun t => 0 < t ∧ run t d = d) T ⟨h0, h⟩
  exact ⟨m, h1, h2, fun s h4 h5 e => h3 s h5 ⟨h4, e⟩⟩

theorem run_comm (s t d) : run s (run t d) = run t (run s d) := by
  rw [← run_add, ← run_add, Nat.add_comm]

/-- From any deck of a loop some number of moves leads to any other. -/
theorem run_back {d T} (h0 : 0 < T) (h : run T d = d) (t : Nat) : ∃ N, run N (run t d) = d := by
  refine ⟨T * (t + 1) - t, ?_⟩
  have : t ≤ T * (t + 1) := Nat.le_trans (Nat.le_succ t) (Nat.le_mul_of_pos_left _ h0)
  rw [← run_add, show t + (T * (t + 1) - t) = T * (t + 1) by omega, run_mul h]

theorem per_shift {d T} (t : Nat) (h : Per d T) : Per (run t d) T := by
  refine ⟨h.1, fun s => ⟨fun e => ?_, fun e => ?_⟩⟩
  · obtain ⟨N, hN⟩ := run_back h.1 ((h.2 T).2 (Nat.dvd_refl T)) t
    rw [← h.2]
    have := congrArg (run N) e
    rw [run_comm N s, hN] at this
    exact this
  · rw [run_comm, (h.2 s).2 e]

theorem mem_below {c z : Nat} : ∀ {d : List Nat}, z ∈ below c d → z = c ∨ z ∈ d
  | [], h => by simp [below] at h
  | x :: r, h => by
    by_cases hr : c ∈ r
    · simp only [below, hr, ite_true, List.mem_cons] at h
      rcases h with h | h
      · simp [h]
      · rcases mem_below h with h | h <;> simp [h]
    · simp only [below, hr, ite_false, List.mem_cons] at h
      rcases h with h | h
      · simp [h]
      · cases r with
        | nil => simp [tuck] at h; simp [h]
        | cons y r =>
          simp only [tuck, List.mem_cons] at h
          rcases h with h | h | h <;> simp [h]

theorem mem_move {z : Nat} {d : List Nat} (h : z ∈ move d) : z ∈ d := by
  cases d with
  | nil => simp [move] at h
  | cons c r =>
    rcases mem_below (List.mem_of_mem_tail h) with h | h
    · simp [h]
    · exact h

theorem mem_run {z : Nat} {d : List Nat} : ∀ {t}, z ∈ run t d → z ∈ d
  | 0, h => h
  | _ + 1, h => mem_run (mem_move h)

/-! ### The colour that comes back soonest -/

/-- On this loop, S is the smallest place at which the bottom-most card of the colour of the
top card is ever found, and it is found there now, with colour a. The deck has more than one colour. -/
structure Low (d : List Nat) (T S a : Nat) : Prop where
  pos : 0 < T
  back : run T d = d
  mixed : ∀ x, ¬ ∀ z ∈ d, z = x
  here : IsPos a d S
  low : ∀ t c p, (run t d)[0]? = some c → IsPos c (run t d) p → S ≤ p

namespace Low
variable {d : List Nat} {T S a : Nat}

theorem two (h : Low d T S a) : 1 < d.length := by
  cases d with
  | nil => exact absurd (by simp) (h.mixed 0)
  | cons x r => cases r with
    | nil => exact absurd (by simp) (h.mixed x)
    | cons y r => simp

theorem top (h : Low d T S a) (t : Nat) : ∃ c p, (run t d)[0]? = some c ∧ IsPos c (run t d) p ∧ S ≤ p := by
  have hl : 0 < (run t d).length := by have := h.two; simp; omega
  have h0 : (run t d)[0]? = some (run t d)[0] := List.getElem?_eq_getElem hl
  obtain ⟨p, hp⟩ := exists_pos (List.getElem_mem hl)
  exact ⟨_, p, h0, hp, h.low _ _ _ h0 hp⟩

theorem second (h : Low d T S a) (t : Nat) : (run (t + 1) d)[0]? = (run t d)[1]? := by
  obtain ⟨c, p, h0, hp, -⟩ := h.top t
  have := h.two
  show (move (run t d))[0]? = _
  rw [move_get h0 hp, ite_eq_left ⟨by omega, by simpa using this⟩]

theorem change (h : Low d T S a) {t x : Nat} (h0 : (run t d)[0]? = some x) : (run (t + 1) d)[0]? ≠ some x := by
  rw [h.second]
  intro h1
  have hb : run T (run t d) = run t d := by rw [run_comm, h.back]
  have hall := no_pair h.pos hb h0 h1
  obtain ⟨N, hN⟩ := run_back h.pos h.back t
  apply h.mixed x
  intro z hz
  rw [← hN] at hz
  exact hall z (mem_run hz)

theorem climb (h : Low d T S a) : ∀ s t b, IsPos b (run t d) s → S ≤ s := by
  intro s
  induction s with
  | zero => intro t b hb; exact h.low t b 0 hb.1 hb
  | succ s ih =>
    intro t b hb
    obtain ⟨c, p, h0, hp, hS⟩ := h.top t
    by_cases hc : b = c
    · subst hc; exact h.low t b _ h0 hb
    · by_cases hs : s + 1 ≤ p + 1
      · have := pos_other h0 hp hb hc
        rw [ite_eq_left hs] at this
        exact Nat.le_succ_of_le (ih (t + 1) b this)
      · omega

theorem isTop (h : Low d T S a) {t b : Nat} (hb : IsPos b (run t d) S) : (run t d)[0]? = some b := by
  obtain ⟨c, p, h0, hp, hS⟩ := h.top t
  by_cases hc : b = c
  · rw [h0, hc]
  · have := pos_other h0 hp hb hc
    rw [ite_eq_left (by omega)] at this
    have := h.climb _ (t + 1) b this
    have hz : S = 0 := by omega
    rw [hz] at hb
    exact hb.1

theorem step2 (h : Low d T S a) {t b : Nat} (hb : IsPos b (run t d) S) :
    S + 1 < d.length ∧ IsPos b (run (t + 1) d) (S + 1) ∧ IsPos b (run (t + 2) d) S := by
  have h0 := h.isTop hb
  obtain ⟨c, p, h0', hp, hS⟩ := h.top (t + 1)
  have hbc : b ≠ c := by
    intro e; subst e; exact h.change h0 h0'
  have hlen : S + 1 < d.length := by
    have h1 := hb.lt
    have h2 := hp.lt
    simp only [run_length] at h1 h2
    by_cases hl : S + 1 < d.length
    · exact hl
    · exfalso
      have hpS : p = S := by omega
      have h3 : (run (t + 1) d)[S]? = some b := by
        show (move (run t d))[S]? = _
        rw [move_get h0 hb, ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
      have := h3.symm.trans (hpS ▸ hp.1)
      simp at this
      exact hbc this
  have h1 : IsPos b (run (t + 1) d) (S + 1) := pos_own h0 hb (by simpa using hlen)
  refine ⟨hlen, h1, ?_⟩
  have := pos_other h0' hp h1 hbc
  rw [ite_eq_left (by omega)] at this
  exact this

theorem evens (h : Low d T S a) {t b : Nat} (hb : IsPos b (run t d) S) (i : Nat) :
    IsPos b (run (t + 2 * i) d) S := by
  induction i with
  | zero => exact hb
  | succ i ih => exact (h.step2 ih).2.2

theorem slide (h : Low d T S a) : ∀ i t, i ≤ S + 1 → (run (t + i) d)[0]? = (run t d)[i]? := by
  have hlen := (h.step2 (t := 0) h.here).1
  intro i
  induction i with
  | zero => intro t _; rfl
  | succ i ih =>
    intro t hi
    rw [show t + (i + 1) = (t + 1) + i by omega, ih (t + 1) (by omega)]
    obtain ⟨c, p, h0, hp, hS⟩ := h.top t
    show (move (run t d))[i]? = _
    rw [move_get h0 hp, ite_eq_left ⟨by omega, by simp; omega⟩]

theorem even (h : Low d T S a) {t b : Nat} (hb : IsPos b (run t d) S) : S % 2 = 0 := by
  have h1 := h.slide S t (by omega)
  rw [hb.1] at h1
  by_cases hS : S % 2 = 0
  · exact hS
  · exfalso
    have h2 := h.isTop (h.evens hb (S / 2))
    have h3 := h.change h2
    rw [show t + 2 * (S / 2) + 1 = t + S by omega] at h3
    exact h3 h1

/-- Two colours that take turns at the same smallest place: a loop of two moves. -/
theorem flat (h : Low d T S a) {t b c : Nat} (hb : IsPos b (run t d) S) (hc : IsPos c (run (t + 1) d) S) :
    Per d 2 := by
  have hlen := (h.step2 hb).1
  have hbt := h.isTop hb
  have hct := h.isTop hc
  have hbc : b ≠ c := by intro e; subst e; exact h.change hbt hct
  have hB : ∀ i, (run (t + 2 * i) d)[0]? = some b := fun i => h.isTop (h.evens hb i)
  have hC : ∀ i, (run (t + 1 + 2 * i) d)[0]? = some c := fun i => h.isTop (h.evens hc i)
  have hS := h.even hb
  have key : run 2 (run t d) = run t d := by
    apply List.ext_getElem?
    intro i
    show (move (run (t + 1) d))[i]? = _
    rw [move_get hct hc]
    have e : ∀ j, (run (t + 1) d)[j]? = _ := fun j => move_get hbt hb j
    rw [e, e]
    simp only [run_length]
    by_cases h1 : i < S
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ← h.slide (i + 1 + 1) t (by omega), ← h.slide i t (by omega)]
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · have h3 := hB (i / 2); have h4 := hB (i / 2 + 1)
        rw [show t + 2 * (i / 2) = t + i by omega] at h3
        rw [show t + 2 * (i / 2 + 1) = t + (i + 1 + 1) by omega] at h4
        rw [h3, h4]
      · have h3 := hC (i / 2); have h4 := hC (i / 2 + 1)
        rw [show t + 1 + 2 * (i / 2) = t + i by omega] at h3
        rw [show t + 1 + 2 * (i / 2 + 1) = t + (i + 1 + 1) by omega] at h4
        rw [h3, h4]
    · by_cases h2 : i = S
      · subst h2
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hb.1]
      · by_cases h3 : i = S + 1
        · subst h3
          rw [ite_eq_right (by omega), ite_eq_left (by omega), ← h.slide (S + 1) t (by omega)]
          have h4 := hC (S / 2)
          rw [show t + 1 + 2 * (S / 2) = t + (S + 1) by omega] at h4
          exact h4.symm
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp : Per (run t d) 2 := by
    refine ⟨by omega, fun s => ⟨fun e => ?_, ?_⟩⟩
    · rcases Nat.mod_two_eq_zero_or_one s with hs | hs
      · exact Nat.dvd_of_mod_eq_zero hs
      · exfalso
        have h3 := hC (s / 2)
        rw [show t + 1 + 2 * (s / 2) = t + s by omega, run_add, e, hbt] at h3
        simp at h3
        exact hbc h3
    · rintro ⟨k, rfl⟩; exact run_mul key k
  obtain ⟨N, hN⟩ := run_back h.pos h.back t
  have := per_shift N hp
  rwa [hN] at this

end Low

/-! ### Taking one colour out -/

/-- The deck without the cards of colour a. -/
def rest (a : Nat) (d : List Nat) : List Nat := d.filter (· != a)

theorem rest_tuck_own (a : Nat) (r) : rest a (tuck a r) = rest a r := by
  cases r <;> simp [tuck, rest, List.filter_cons]

theorem rest_below_own (a : Nat) : ∀ d, rest a (below a d) = rest a d
  | [] => rfl
  | x :: r => by
    have ih := rest_below_own a r
    have it := rest_tuck_own a r
    simp only [rest] at ih it ⊢
    by_cases h : a ∈ r
    · simp only [below, h, ite_true, List.filter_cons, ih]
    · simp only [below, h, ite_false, List.filter_cons, it]

theorem rest_move_own (a : Nat) (r) : rest a (move (a :: r)) = rest a (a :: r) := by
  have := rest_below_own a (a :: r)
  by_cases h : a ∈ r <;> simp only [move, below, h, ite_true, ite_false, List.tail_cons] at this ⊢ <;>
    simpa [rest, List.filter_cons] using this

theorem mem_rest {a x : Nat} {d} : x ∈ rest a d ↔ x ∈ d ∧ x ≠ a := by simp [rest]

theorem rest_id {a : Nat} {d : List Nat} (h : a ∉ d) : rest a d = d := by
  rw [rest, List.filter_eq_self]
  intro x hx
  have : x ≠ a := by intro e; exact h (e ▸ hx)
  simpa using this

theorem rest_below_other {a c : Nat} (hac : c ≠ a) : ∀ d p, IsPos c d p → (∀ i, p < i → d[i]? ≠ some a) →
    rest a (below c d) = below c (rest a d)
  | [], p, h, _ => by simp [IsPos] at h
  | x :: r, p, h, ha => by
    by_cases hr : c ∈ r
    · obtain ⟨q, hq⟩ := exists_pos hr
      have hp : p = q + 1 := by
        refine h.uniq ⟨by simpa using hq.1, ?_⟩
        intro i hi
        cases i with
        | zero => omega
        | succ i => simpa using hq.2 i (by omega)
      subst hp
      have ih := rest_below_other hac r q hq (fun i hi => by simpa using ha (i + 1) (by omega))
      have hr' : c ∈ rest a r := mem_rest.2 ⟨hr, hac⟩
      by_cases hx : x = a
      · subst hx
        have e : rest x (x :: r) = rest x r := by simp [rest]
        rw [e, ← ih]
        simp [below, hr, rest]
      · have e : ∀ l, rest a (x :: l) = x :: rest a l := fun l => by simp [rest, hx]
        rw [e]
        simp only [below, hr, hr', ite_true]
        rw [e, ih]
    · have hp : p = 0 := by
        cases p with
        | zero => rfl
        | succ p => exact absurd (List.mem_of_getElem? (by simpa using h.1)) hr
      subst hp
      have hx : x = c := by simpa using h.1
      subst hx
      have har : a ∉ x :: r := by
        intro hm
        rcases List.mem_cons.1 hm with hm | hm
        · exact hac hm.symm
        · obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
          exact ha (i + 1) (by omega) (by simpa using hi)
      rw [rest_id har, rest_id]
      intro hm
      rcases mem_below hm with hm | hm
      · exact hac hm.symm
      · exact har hm

theorem rest_move_other {a c : Nat} (hac : c ≠ a) {r p} (h : IsPos c (c :: r) p)
    (ha : ∀ i, p < i → (c :: r)[i]? ≠ some a) : rest a (move (c :: r)) = move (rest a (c :: r)) := by
  have h1 := rest_below_other hac _ p h ha
  have e : ∀ l, rest a (c :: l) = c :: rest a l := fun l => by simp [rest, hac]
  rw [e] at h1 ⊢
  simp only [move, ← h1]
  by_cases hr : c ∈ r <;> simp only [below, hr, ite_true, ite_false, List.tail_cons, e]

/-- A deck is known from the places of one colour and the rest. -/
theorem mask_ext (a : Nat) : ∀ l l' : List Nat, rest a l = rest a l' →
    (∀ j : Nat, l[j]? = some a ↔ l'[j]? = some a) → l.length = l'.length → l = l'
  | [], l', _, _, h => by cases l' <;> simp_all
  | x :: l, [], _, _, h => by simp at h
  | x :: l, y :: l', h1, h2, h3 => by
    have h0 : x = a ↔ y = a := by simpa using h2 0
    have ht := mask_ext a l l'
    have h2' : ∀ j : Nat, l[j]? = some a ↔ l'[j]? = some a := fun j => by simpa using h2 (j + 1)
    have h3' : l.length = l'.length := by simpa using h3
    by_cases hx : x = a
    · have hy := h0.1 hx
      subst hx; subst hy
      have : rest y l = rest y l' := by simpa [rest] using h1
      rw [ht this h2' h3']
    · have hy : y ≠ a := fun e => hx (h0.2 e)
      have : x = y ∧ rest a l = rest a l' := by simpa [rest, hx, hy] using h1
      rw [this.1, ht this.2 h2' h3']

theorem rest_lt {a : Nat} : ∀ {d : List Nat}, a ∈ d → (rest a d).length < d.length
  | [], h => by simp at h
  | x :: r, h => by
    have hle : (rest a r).length ≤ r.length := List.length_filter_le _ _
    by_cases hx : x = a
    · have : rest a (x :: r) = rest a r := by simp [rest, hx]
      rw [this]; simp; omega
    · have hr : a ∈ r := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hx
        · exact h
      have : rest a (x :: r) = x :: rest a r := by simp [rest, hx]
      rw [this]
      have := rest_lt hr
      simpa using this

namespace Low
variable {d : List Nat} {T S a : Nat}

/-- At odd times, if no other colour uses the smallest place. -/
theorem odd (h : Low d T S a) (hD : ∀ i c, ¬ IsPos c (run (2 * i + 1) d) S) (i : Nat) :
    ∃ c r p, run (2 * i + 1) d = c :: r ∧ c ≠ a ∧ IsPos c (c :: r) p ∧ S + 1 < p ∧ IsPos a (c :: r) (S + 1) := by
  have h1 := h.evens (t := 0) h.here i
  rw [Nat.zero_add] at h1
  have h2 := (h.step2 h1).2.1
  obtain ⟨c, p, h0, hp, hS⟩ := h.top (2 * i + 1)
  have hca : c ≠ a := by intro e; subst e; exact h.change (h.isTop h1) h0
  have h3 : p ≠ S := by intro e; subst e; exact hD i c hp
  have h4 := hp.ne h2 hca
  cases hr : run (2 * i + 1) d with
  | nil => rw [hr] at h0; simp at h0
  | cons x r =>
    rw [hr] at h0 hp h2
    have : x = c := by simpa using h0
    subst this
    exact ⟨x, r, p, rfl, hca, hp, by omega, h2⟩

theorem rest_step (h : Low d T S a) (i : Nat) :
    rest a (run (2 * i + 1) d) = rest a (run (2 * i) d) := by
  have h1 := h.evens (t := 0) h.here i
  rw [Nat.zero_add] at h1
  have h0 := h.isTop h1
  show rest a (move (run (2 * i) d)) = _
  cases hr : run (2 * i) d with
  | nil => rfl
  | cons x r =>
    rw [hr] at h0
    have : x = a := by simpa using h0
    subst this
    exact rest_move_own x r

/-- Without colour a the deck obeys the same rule, at half the speed. -/
theorem rest_run (h : Low d T S a) (hD : ∀ i c, ¬ IsPos c (run (2 * i + 1) d) S) (i : Nat) :
    run i (rest a d) = rest a (run (2 * i) d) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show move (run i (rest a d)) = rest a (move (run (2 * i + 1) d))
    rw [ih, ← h.rest_step i]
    obtain ⟨c, r, p, h1, h2, h3, h4, h5⟩ := h.odd hD i
    rw [h1, rest_move_other h2 h3 (fun j hj => h5.2 j (by omega))]

theorem mask (h : Low d T S a) (i j : Nat) : (run (2 * i) d)[j]? = some a ↔ (j ≤ S ∧ j % 2 = 0) := by
  have h1 := h.evens (t := 0) h.here i
  rw [Nat.zero_add] at h1
  by_cases hj : j ≤ S
  · rw [← h.slide j (2 * i) (by omega)]
    have h2 := h.isTop (h.evens (t := 0) h.here (i + j / 2))
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · rw [show 0 + 2 * (i + j / 2) = 2 * i + j by omega] at h2
      simp [h2, hj, hm]
    · have h3 := h.change h2
      rw [show 0 + 2 * (i + j / 2) + 1 = 2 * i + j by omega] at h3
      simp [h3, hm]
  · simp [h1.2 j (by omega), hj]

theorem double (h : Low d T S a) (hD : ∀ i c, ¬ IsPos c (run (2 * i + 1) d) S) {T' : Nat}
    (hT : Per (rest a d) T') : Per d (2 * T') := by
  refine ⟨by have := hT.1; omega, fun s => ⟨fun e => ?_, ?_⟩⟩
  · have h0 := h.isTop (t := 0) h.here
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · have h1 := h.rest_run hD (s / 2)
      rw [show 2 * (s / 2) = s by omega, e] at h1
      obtain ⟨k, hk⟩ := (hT.2 _).1 h1
      exact ⟨k, by rw [Nat.mul_assoc, ← hk]; omega⟩
    · exfalso
      have h2 := h.change (h.isTop (h.evens (t := 0) h.here (s / 2)))
      rw [show 0 + 2 * (s / 2) + 1 = s by omega, e] at h2
      exact h2 h0
  · rintro ⟨k, rfl⟩
    have h1 := h.rest_run hD (T' * k)
    rw [(hT.2 _).2 ⟨k, rfl⟩] at h1
    rw [Nat.mul_assoc]
    refine mask_ext a _ _ h1.symm (fun j => ?_) (by simp)
    rw [h.mask]
    have := h.mask 0 j
    exact this.symm

end Low

theorem mono_move {x : Nat} {d : List Nat} (h : ∀ z ∈ d, z = x) : move d = d := by
  have h1 : d = List.replicate d.length x := List.eq_replicate_iff.2 ⟨rfl, h⟩
  have h2 : move d = List.replicate d.length x :=
    List.eq_replicate_iff.2 ⟨by simp, fun z hz => h z (mem_move hz)⟩
  rw [h2, ← h1]

/-- The whole story of a loop: its length is 2^k, and k is small. -/
theorem loop_main : ∀ n (d : List Nat) T, d.length = n → d ≠ [] → 0 < T → run T d = d →
    ∃ k, Per d (2 ^ k) ∧ (2 * k + 1 ≤ n ∨ (n = 2 ∧ k = 1)) ∧
      ((∀ t, ∃ c r, run t d = c :: r ∧ c ∈ r) → 2 * k + 2 ≤ n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d T hn hd hT hback
    have hn1 : 0 < n := by rw [← hn]; exact List.length_pos_iff.2 hd
    by_cases hm : ∃ x, ∀ z ∈ d, z = x
    · obtain ⟨x, hx⟩ := hm
      have hmove := mono_move hx
      have hrun : ∀ s, run s d = d := by
        intro s
        induction s with
        | zero => rfl
        | succ s ih => show move (run s d) = d; rw [ih, hmove]
      refine ⟨0, ⟨by simp, fun s => by simp [hrun s]⟩, by omega, fun h => ?_⟩
      obtain ⟨c, r, h1, h2⟩ := h 0
      have h1 : d = c :: r := h1
      have := List.length_pos_of_mem h2
      rw [h1] at hn
      simp at hn
      omega
    · have hmix : ∀ x, ¬ ∀ z ∈ d, z = x := fun x h => hm ⟨x, h⟩
      have hex : ∃ s, ∃ t c, (run t d)[0]? = some c ∧ IsPos c (run t d) s := by
        have hl : 0 < d.length := by omega
        obtain ⟨p, hp⟩ := exists_pos (List.getElem_mem hl)
        exact ⟨p, 0, _, List.getElem?_eq_getElem hl, hp⟩
      obtain ⟨s0, hs0⟩ := hex
      obtain ⟨S, ⟨t0, a, htop, hpos⟩, hleast⟩ := least (P := fun s => ∃ t c, (run t d)[0]? = some c ∧ IsPos c (run t d) s) s0 hs0
      have hback' : run T (run t0 d) = run t0 d := by rw [run_comm, hback]
      obtain ⟨N, hN⟩ := run_back hT hback t0
      -- from now on, start at that moment
      have low : Low (run t0 d) T S a := by
        refine ⟨hT, hback', ?_, hpos, ?_⟩
        · intro x hx
          apply hmix x
          intro z hz
          rw [← hN] at hz
          exact hx z (mem_run hz)
        · intro t c p h1 h2
          rw [← run_add] at h1 h2
          by_cases hp : S ≤ p
          · exact hp
          · exact absurd ⟨_, c, h1, h2⟩ (hleast p (by omega))
      have hlen : (run t0 d).length = n := by simp [hn]
      have hns : (∀ t, ∃ c r, run t d = c :: r ∧ c ∈ r) → ∀ t, ∃ c r, run t (run t0 d) = c :: r ∧ c ∈ r := by
        intro h t; rw [← run_add]; exact h _
      have hper : ∀ k, Per (run t0 d) k → Per d k := by
        intro k hk
        have := per_shift N hk
        rwa [hN] at this
      generalize run t0 d = e at low hlen hns hper
      suffices h : ∃ k, Per e (2 ^ k) ∧ (2 * k + 1 ≤ n ∨ (n = 2 ∧ k = 1)) ∧
          ((∀ t, ∃ c r, run t e = c :: r ∧ c ∈ r) → 2 * k + 2 ≤ n) by
        obtain ⟨k, h1, h2, h3⟩ := h
        exact ⟨k, hper _ h1, h2, fun h => h3 (hns h)⟩
      have hSlen := (low.step2 (t := 0) low.here).1
      have hSeven := low.even (t := 0) low.here
      have ha0 := low.isTop (t := 0) low.here
      -- if the top card has a companion now, S is not 0
      have hS0 : (∀ t, ∃ c r, run t e = c :: r ∧ c ∈ r) → S ≠ 0 ∧ ∃ r, e = a :: r ∧ a ∈ r := by
        intro h
        obtain ⟨c, r, h1, h2⟩ := h 0
        have h1 : e = c :: r := h1
        have hca : c = a := by
          have : (run 0 e)[0]? = some c := by show e[0]? = _; rw [h1]; rfl
          rw [ha0] at this; simpa using this.symm
        subst hca
        refine ⟨?_, r, h1, h2⟩
        intro hS
        obtain ⟨i, hi⟩ := List.getElem?_of_mem h2
        have := low.here.2 (i + 1) (by omega)
        rw [h1] at this
        exact this (by simpa using hi)
      by_cases hD : ∃ i c, IsPos c (run (2 * i + 1) e) S
      · obtain ⟨i, c, hc⟩ := hD
        have h1 := low.evens (t := 0) low.here i
        rw [Nat.zero_add] at h1
        refine ⟨1, low.flat h1 hc, by omega, fun h => ?_⟩
        have := (hS0 h).1
        omega
      · have hD : ∀ i c, ¬ IsPos c (run (2 * i + 1) e) S := fun i c h => hD ⟨i, c, h⟩
        have hrr := low.rest_run hD
        have hae : a ∈ e := List.mem_of_getElem? low.here.1
        have hlt := rest_lt hae
        have hcomp : ∀ i, ∃ c r, run i (rest a e) = c :: r ∧ c ∈ r := by
          intro i
          obtain ⟨c, r, p, h1, h2, h3, h4, h5⟩ := low.odd hD i
          rw [hrr, ← low.rest_step, h1]
          refine ⟨c, rest a r, by simp [rest, h2], mem_rest.2 ⟨?_, h2⟩⟩
          have := h3.1
          rw [show p = p - 1 + 1 by omega, List.getElem?_cons_succ] at this
          exact List.mem_of_getElem? this
        have hne : rest a e ≠ [] := by
          obtain ⟨c, r, h1, -⟩ := hcomp 0
          have h1 : rest a e = c :: r := h1
          rw [h1]; simp
        have hrT : run T (rest a e) = rest a e := by
          rw [hrr, Nat.mul_comm, run_mul low.back]
        obtain ⟨k, h1, h2, h3⟩ := ih _ (by omega) (rest a e) T rfl hne hT hrT
        have h3 := h3 hcomp
        refine ⟨k + 1, ?_, by omega, fun h => ?_⟩
        · have := low.double hD h1
          rwa [Nat.pow_succ, Nat.mul_comm]
        · obtain ⟨-, r, h4, h5⟩ := hS0 h
          have h6 : rest a e = rest a r := by simp [h4, rest]
          have h7 := rest_lt h5
          have h8 : e.length = r.length + 1 := by simp [h4]
          rw [h6] at h3
          omega
