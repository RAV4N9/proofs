import Deck.Defs

/-- The bottom-most card of colour x lies at place p (the top is place 0). -/
def IsPos (x : Nat) (d : List Nat) (p : Nat) : Prop :=
  d[p]? = some x ∧ ∀ i, p < i → d[i]? ≠ some x

theorem exists_pos {x : Nat} : ∀ {d : List Nat}, x ∈ d → ∃ p, IsPos x d p
  | [], h => by simp at h
  | y :: r, h => by
    by_cases hr : x ∈ r
    · obtain ⟨p, h1, h2⟩ := exists_pos hr
      refine ⟨p + 1, by simpa using h1, ?_⟩
      intro i hi
      cases i with
      | zero => omega
      | succ i => simpa using h2 i (by omega)
    · have hx : x = y := by simpa [hr] using h
      refine ⟨0, by simp [hx], ?_⟩
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        intro h
        exact hr (List.mem_of_getElem? (by simpa using h))

theorem IsPos.lt {x d p} (h : IsPos x d p) : p < d.length := by
  have := h.1
  exact (List.getElem?_eq_some_iff.1 this).1

theorem IsPos.uniq {x d p q} (h : IsPos x d p) (h' : IsPos x d q) : p = q := by
  rcases Nat.lt_trichotomy p q with hl | hl | hl
  · exact absurd h'.1 (h.2 q hl)
  · exact hl
  · exact absurd h.1 (h'.2 p hl)

theorem IsPos.ne {x y d p q} (h : IsPos x d p) (h' : IsPos y d q) (hxy : x ≠ y) : p ≠ q := by
  intro e
  subst e
  have := h.1.symm.trans h'.1
  simp at this
  exact hxy this

theorem tuck_get (c : Nat) (r : List Nat) (i : Nat) :
    (tuck c r)[i]? = if i = 0 ∧ 0 < r.length then r[0]? else
      if i = 1 ∨ (i = 0 ∧ r.length = 0) then (if i = 1 ∧ r.length = 0 then none else some c) else r[i - 1]? := by
  cases r with
  | nil => cases i with
    | zero => simp [tuck]
    | succ i => cases i <;> simp [tuck]
  | cons y r => cases i with
    | zero => simp [tuck]
    | succ i => cases i <;> simp [tuck]

theorem below_get (c : Nat) : ∀ (d : List Nat) (p : Nat), IsPos c d p → ∀ i,
    (below c d)[i]? = if i ≤ p + 1 ∧ i < d.length then d[i]? else
      if i = p + 2 ∧ p + 1 < d.length ∨ (i = p + 1 ∧ p + 1 = d.length) then some c else d[i - 1]?
  | [], p, h, i => by simp [IsPos] at h
  | x :: r, p, h, i => by
    by_cases hr : c ∈ r
    · obtain ⟨q, hq⟩ := exists_pos hr
      have hp : p = q + 1 := by
        refine h.uniq ⟨by simpa using hq.1, ?_⟩
        intro i hi
        cases i with
        | zero => omega
        | succ i => simpa using hq.2 i (by omega)
      subst hp
      have hl := hq.lt
      simp only [below, hr, ite_true]
      cases i with
      | zero => simp
      | succ i =>
        have ih := below_get c r q hq i
        simp only [List.getElem?_cons_succ, List.length_cons, ih, Nat.add_sub_cancel]
        have e1 : (i + 1 ≤ q + 1 + 1 ∧ i + 1 < r.length + 1) ↔ (i ≤ q + 1 ∧ i < r.length) := by omega
        have e2 : (i + 1 = q + 1 + 2 ∧ q + 1 + 1 < r.length + 1 ∨ i + 1 = q + 1 + 1 ∧ q + 1 + 1 = r.length + 1)
          ↔ (i = q + 2 ∧ q + 1 < r.length ∨ i = q + 1 ∧ q + 1 = r.length) := by omega
        simp only [e1, e2]
        split
        · rfl
        · split
          · rfl
          · cases i with
            | zero => omega
            | succ i => simp
    · have hp : p = 0 := by
        cases p with
        | zero => rfl
        | succ p => exact absurd (List.mem_of_getElem? (by simpa using h.1)) hr
      subst hp
      simp only [below, hr, ite_false]
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem?_cons_succ, tuck_get, List.length_cons, Nat.add_sub_cancel]
        cases r with
        | nil => cases i with
          | zero => simp
          | succ i => cases i <;> simp
        | cons y r => cases i with
          | zero => simp
          | succ i => cases i <;> simp

/-- What one move does, place by place. -/
theorem move_get {c : Nat} {d : List Nat} {p : Nat} (h0 : d[0]? = some c) (h : IsPos c d p) (i : Nat) :
    (move d)[i]? = if i ≤ p ∧ i + 1 < d.length then d[i + 1]? else
      if i = p + 1 ∧ p + 1 < d.length ∨ (i = p ∧ p + 1 = d.length) then some c else d[i]? := by
  cases d with
  | nil => simp at h0
  | cons x r =>
    have hx : x = c := by simpa using h0
    subst hx
    simp only [move, List.getElem?_tail]
    rw [below_get x (x :: r) p h (i + 1)]
    have e1 : (i + 1 ≤ p + 1 ∧ i + 1 < (x :: r).length) ↔ (i ≤ p ∧ i + 1 < (x :: r).length) := by omega
    have e2 : (i + 1 = p + 2 ∧ p + 1 < (x :: r).length ∨ i + 1 = p + 1 ∧ p + 1 = (x :: r).length)
      ↔ (i = p + 1 ∧ p + 1 < (x :: r).length ∨ i = p ∧ p + 1 = (x :: r).length) := by omega
    simp only [e1, e2, Nat.add_sub_cancel]

theorem tuck_length (c r) : (tuck c r).length = r.length + 1 := by cases r <;> simp [tuck]

theorem below_length (c : Nat) : ∀ d : List Nat, d ≠ [] → (below c d).length = d.length + 1
  | [], h => absurd rfl h
  | x :: r, _ => by
    by_cases hr : c ∈ r
    · simp [below, hr, below_length c r (List.ne_nil_of_mem hr)]
    · simp [below, hr, tuck_length]

@[simp] theorem move_length (d : List Nat) : (move d).length = d.length := by
  cases d with
  | nil => rfl
  | cons c r => simp [move, below_length]

@[simp] theorem run_length (t d) : (run t d).length = d.length := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, ih]

theorem run_add (s t : Nat) (d : List Nat) : run (s + t) d = run t (run s d) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc]; simp [run, ih]

theorem run_mul {T : Nat} {d : List Nat} (h : run T d = d) (k : Nat) : run (T * k) d = d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, run_add, ih, h]

/-- How the bottom-most card of another colour moves. -/
theorem pos_other {a c : Nat} {d : List Nat} {p s : Nat} (h0 : d[0]? = some c) (hc : IsPos c d p)
    (ha : IsPos a d s) (hac : a ≠ c) : IsPos a (move d) (if s ≤ p + 1 then s - 1 else s) := by
  have hs : s ≠ 0 := by
    intro e; subst e; have := h0.symm.trans ha.1; simp at this; exact hac this.symm
  have hl := ha.lt
  have hl' := hc.lt
  have hne := ha.ne hc hac
  have hca : some c ≠ some a := by simpa using fun e => hac e.symm
  constructor
  · rw [move_get h0 hc]
    split
    · rw [ite_eq_left (by omega)]
      rw [show s - 1 + 1 = s by omega]; exact ha.1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ha.1
  · intro i hi
    rw [move_get h0 hc]
    split
    · exact ha.2 _ (by split at hi <;> omega)
    · split
      · exact hca
      · split at hi
        · exact ha.2 _ (by omega)
        · exact ha.2 _ hi

/-- How the bottom-most card of the top card's own colour moves. -/
theorem pos_own {c : Nat} {d : List Nat} {p : Nat} (h0 : d[0]? = some c) (hc : IsPos c d p)
    (hp : p + 1 < d.length) : IsPos c (move d) (p + 1) := by
  constructor
  · rw [move_get h0 hc, ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro i hi
    rw [move_get h0 hc, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact hc.2 _ (by omega)

/-! ### Equal neighbours at the top -/

/-- The number of neighbours of equal colour that still have another colour below them. -/
def loose : List Nat → Nat
  | x :: y :: r => (if x = y ∧ ∃ z ∈ r, z ≠ x then 1 else 0) + loose (y :: r)
  | _ => 0

def pairs : List Nat → Nat
  | x :: y :: r => (if x = y then 1 else 0) + pairs (y :: r)
  | _ => 0

theorem loose_split (c y : Nat) (hy : y ≠ c) (X : List Nat) : ∀ A : List Nat,
    loose (A ++ c :: y :: X) = pairs (A ++ [c]) + loose (y :: X)
  | [] => by simp [loose, pairs, Ne.symm hy]
  | [x] => by
    have h : (x = c ∧ ∃ z ∈ y :: X, z ≠ x) ↔ x = c :=
      ⟨fun h => h.1, fun h => ⟨h, y, by simp, h ▸ hy⟩⟩
    have := loose_split c y hy X []
    simp only [List.nil_append, List.cons_append] at this ⊢
    rw [loose, this]
    simp only [h, pairs]
    omega
  | x :: x' :: A => by
    have h : (x = x' ∧ ∃ z ∈ A ++ c :: y :: X, z ≠ x) ↔ x = x' := by
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      by_cases hc : c = x
      · exact ⟨y, by simp, hc ▸ hy⟩
      · exact ⟨c, by simp, hc⟩
    have := loose_split c y hy X (x' :: A)
    simp only [List.cons_append] at this ⊢
    rw [loose, this]
    simp only [h, pairs]
    omega

theorem loose_bottom (c : Nat) : ∀ A : List Nat, loose (A ++ [c, c]) = loose (A ++ [c])
  | [] => by simp [loose]
  | [x] => by
    simp only [List.cons_append, List.nil_append, loose]
    have : ¬ (x = c ∧ ∃ z ∈ [c], z ≠ x) := by
      rintro ⟨h, z, hz, h'⟩; simp at hz; exact h' (hz.trans h.symm)
    rw [ite_eq_right this]
    simp
  | x :: x' :: A => by
    have := loose_bottom c (x' :: A)
    simp only [List.cons_append] at this ⊢
    rw [loose, loose, this]
    have h : (∃ z ∈ A ++ [c, c], z ≠ x) ↔ ∃ z ∈ A ++ [c], z ≠ x := by simp
    simp only [h]

theorem split_last {c : Nat} : ∀ {d : List Nat}, c ∈ d → ∃ A B, d = A ++ c :: B ∧ c ∉ B
  | [], h => by simp at h
  | x :: r, h => by
    by_cases hr : c ∈ r
    · obtain ⟨A, B, h1, h2⟩ := split_last hr
      exact ⟨x :: A, B, by simp [h1], h2⟩
    · have : c = x := by simpa [hr] using h
      exact ⟨[], r, by simp [this], hr⟩

theorem below_split (c : Nat) (B : List Nat) (hB : c ∉ B) : ∀ A : List Nat,
    below c (A ++ c :: B) = A ++ c :: tuck c B
  | [] => by simp [below, hB]
  | x :: A => by simp [below, below_split c B hB A]

theorem loose_cons_le (y : Nat) (B : List Nat) : loose B ≤ loose (y :: B) := by
  cases B with
  | nil => simp [loose]
  | cons b B => simp only [loose]; omega

theorem loose_cons_ne {y b : Nat} (B : List Nat) (h : y ≠ b) : loose (y :: b :: B) = loose (b :: B) := by
  simp [loose, h]

theorem loose_move (c : Nat) (r : List Nat) :
    loose (move (c :: r)) + (if r[0]? = some c ∧ ∃ z ∈ r, z ≠ c then 1 else 0) ≤ loose (c :: r) := by
  by_cases hr : c ∈ r
  · obtain ⟨A, B, h1, h2⟩ := split_last hr
    have hm : move (c :: r) = A ++ c :: tuck c B := by
      have := below_split c B h2 (c :: A)
      simp only [List.cons_append, ← h1] at this
      simp [move, this]
    have htop : loose (c :: r) = (if r[0]? = some c ∧ ∃ z ∈ r, z ≠ c then 1 else 0) + loose r := by
      cases r with
      | nil => simp at hr
      | cons y r =>
        rw [loose]
        have : (c = y ∧ ∃ z ∈ r, z ≠ c) ↔ ((y :: r)[0]? = some c ∧ ∃ z ∈ y :: r, z ≠ c) := by
          constructor
          · rintro ⟨rfl, z, hz, h⟩; exact ⟨by simp, z, by simp [hz], h⟩
          · rintro ⟨h, z, hz, h'⟩
            have : y = c := by simpa using h
            subst this
            refine ⟨rfl, z, ?_, h'⟩
            simpa [h'] using hz
        simp only [this]
    have : loose (move (c :: r)) ≤ loose r := by
      rw [hm, h1]
      cases B with
      | nil => simp only [tuck]; rw [loose_bottom]; exact Nat.le_refl _
      | cons y B =>
        have hy : y ≠ c := by intro e; exact h2 (by simp [e])
        simp only [tuck]
        rw [loose_split c y hy, loose_split c y hy, loose_cons_ne _ hy]
        have h3 : loose (c :: B) = loose B := by
          cases B with
          | nil => simp [loose]
          | cons b B => exact loose_cons_ne _ (by intro e; exact h2 (by simp [e]))
        have := loose_cons_le y B
        omega
    omega
  · have h0 : ¬ (r[0]? = some c ∧ ∃ z ∈ r, z ≠ c) := by
      rintro ⟨h, _⟩; exact hr (List.mem_of_getElem? h)
    rw [ite_eq_right h0]
    have hm : move (c :: r) = tuck c r := by simp [move, below, hr]
    rw [hm]
    cases r with
    | nil => simp [tuck, loose]
    | cons y B =>
      have hy : y ≠ c := by intro e; exact hr (by simp [e])
      simp only [tuck]
      rw [loose_cons_ne _ hy, loose_cons_ne _ hy.symm]
      have h3 : loose (c :: B) = loose B := by
        cases B with
        | nil => simp [loose]
        | cons b B => exact loose_cons_ne _ (by intro e; exact hr (by simp [e]))
      have := loose_cons_le y B
      omega

theorem loose_move_le (d : List Nat) : loose (move d) ≤ loose d := by
  cases d with
  | nil => exact Nat.le_refl _
  | cons c r => have := loose_move c r; omega

theorem loose_run_le (t : Nat) (d : List Nat) : loose (run t d) ≤ loose d := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (loose_move_le _) ih

/-- On a loop, if the top two cards have the same colour, then the whole deck has it. -/
theorem no_pair {d : List Nat} {T : Nat} (hT : 0 < T) (h : run T d = d) {c : Nat}
    (h0 : d[0]? = some c) (h1 : d[1]? = some c) : ∀ z ∈ d, z = c := by
  cases d with
  | nil => simp at h0
  | cons x r =>
    have hx : x = c := by simpa using h0
    subst hx
    have h1 : r[0]? = some x := by simpa using h1
    have hle := loose_move x r
    have : loose (x :: r) ≤ loose (move (x :: r)) := by
      have := loose_run_le (T - 1) (move (x :: r))
      have e : run (T - 1) (move (x :: r)) = run T (x :: r) := by
        have := run_add 1 (T - 1) (x :: r)
        rw [show 1 + (T - 1) = T by omega] at this
        rw [this]; rfl
      rw [e, h] at this
      exact this
    have hn : ¬ (r[0]? = some x ∧ ∃ z ∈ r, z ≠ x) := by
      intro hh; rw [ite_eq_left hh] at hle; omega
    intro z hz
    by_cases hzx : z = x
    · exact hzx
    · have hz' : z ∈ r := by simpa [hzx] using hz
      exact absurd ⟨h1, z, hz', hzx⟩ hn
