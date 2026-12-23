import Cloth.Recurrence.Key
/-! The recurrence that determines `s`, and what follows from it. -/
namespace Cloth.Rec

/-! ### Sets of threads as pairs of masks -/

/-- The warps in `X` and the wefts in `Y` lie over all other threads wherever they cross. -/
def OnTop {m n : Nat} (A : Cloth m n) (X : Fin m → Bool) (Y : Fin n → Bool) : Prop :=
  (∀ i j, X i = true → Y j = false → A i j = true) ∧ (∀ i j, X i = false → Y j = true → A i j = false)

/-- The set of threads is not empty. -/
def Nonempt {m n : Nat} (X : Fin m → Bool) (Y : Fin n → Bool) : Prop :=
  (∃ i, X i = true) ∨ (∃ j, Y j = true)

/-- The set of threads is not all of them. -/
def Proper {m n : Nat} (X : Fin m → Bool) (Y : Fin n → Bool) : Prop :=
  (∃ i, X i = false) ∨ (∃ j, Y j = false)

theorem mem_allFuns_bool {k : Nat} (X : Fin k → Bool) : X ∈ allFuns [true, false] k :=
  mem_allFuns X fun i => by cases X i <;> simp

theorem hangsTogether_iff_masks {m n : Nat} (A : Cloth m n) :
    HangsTogether A ↔ ∀ X Y, Nonempt X Y → Proper X Y → ¬ OnTop A X Y := by
  rw [hangsTogether_iff_search]
  constructor
  · intro h X Y h1 h2 h3
    exact h X (mem_allFuns_bool X) Y (mem_allFuns_bool Y)
      ⟨h1, h2, fun i j => ⟨h3.1 i j, fun hb ha => h3.2 i j ha hb⟩⟩
  · rintro h X _ Y _ ⟨h1, h2, h3⟩
    exact h X Y h1 h2 ⟨fun i j => (h3 i j).1, fun i j ha hb => (h3 i j).2 hb ha⟩

/-! ### From functions to lists -/

theorem words_eq {α β : Type} (g : α → β) (L : List α) (k : Nat) :
    words (L.map g) k = (allFuns L k).map (fun A => List.ofFn (fun i => g (A i))) := by
  induction k with
  | zero => simp [words, allFuns]
  | succ k ih =>
    simp only [words, allFuns, ih, List.map_flatMap, List.flatMap_map, List.map_map]
    refine congrArg (fun h => List.flatMap h L) (funext fun a => ?_)
    apply List.map_congr_left
    intro f _
    simp [List.ofFn_succ]

theorem masks_eq (k : Nat) : masks k = (allFuns [true, false] k).map (fun X => List.ofFn X) := by
  have := words_eq (fun b : Bool => b) [true, false] k
  simpa [masks, B2] using this

/-- A cloth as a list of rows. -/
def rows {m n : Nat} (A : Fin m → Fin n → Bool) : List (List Bool) := List.ofFn (fun i => List.ofFn (A i))

theorem cloths_eq (m n : Nat) : cloths m n = (allCloths m n).map rows := by
  simp only [cloths, masks_eq, words_eq]
  rfl

theorem exists_ofFn (k : Nat) (w : List Bool) (h : w.length = k) : ∃ X : Fin k → Bool, w = List.ofFn X := by
  have := (mem_masks k w).mpr h
  rw [masks_eq] at this
  obtain ⟨X, _, hX⟩ := List.mem_map.mp this
  exact ⟨X, hX.symm⟩

theorem leb_ofFn (k : Nat) (X Y : Fin k → Bool) :
    leb (List.ofFn X) (List.ofFn Y) = true ↔ ∀ i, X i = true → Y i = true := by
  induction k with
  | zero => simp [leb]
  | succ k ih =>
    simp only [List.ofFn_succ, leb, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    cases X 0 <;> simp

theorem neg_ofFn (k : Nat) (X : Fin k → Bool) : neg (List.ofFn X) = List.ofFn (fun i => !(X i)) := by
  simp only [neg, List.map_ofFn]; rfl

theorem top_ofFn (m n : Nat) (A : Fin m → Fin n → Bool) (X : Fin m → Bool) (Y : Fin n → Bool) :
    top (List.ofFn X) (List.ofFn Y) (rows A) = true ↔ OnTop A X Y := by
  induction m with
  | zero => simp [rows, top, OnTop]
  | succ m ih =>
    have := ih (fun i => A i.succ) (fun i => X i.succ)
    simp only [rows, OnTop] at this
    simp only [rows, OnTop, List.ofFn_succ, Fin.forall_fin_succ]
    cases hX : X 0
    · simp only [top, Bool.and_eq_true, this, neg_ofFn, leb_ofFn]
      simp
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, a, c⟩
      · rintro ⟨b, a, c⟩; exact ⟨a, b, c⟩
    · simp only [top, Bool.and_eq_true, this, neg_ofFn, leb_ofFn]
      simp [and_assoc]

theorem cnt_pos_ofFn (k : Nat) (X : Fin k → Bool) : 0 < cnt (List.ofFn X) ↔ ∃ i, X i = true := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    simp only [List.ofFn_succ, Fin.exists_fin_succ]
    cases X 0 <;> simp [cnt, ih]

theorem cnt_lt_ofFn (k : Nat) (X : Fin k → Bool) : cnt (List.ofFn X) < k ↔ ∃ i, X i = false := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := cnt_le (List.ofFn (fun i : Fin k => X i.succ))
    simp only [List.length_ofFn] at this
    simp only [List.ofFn_succ, Fin.exists_fin_succ]
    cases X 0
    · simp [cnt]; omega
    · simp [cnt, ih]

theorem strong_rows (m n : Nat) (A : Fin m → Fin n → Bool) :
    strong m n (rows A) = true ↔ HangsTogether A := by
  rw [strong_iff, hangsTogether_iff_masks]
  constructor
  · intro h X Y h1 h2 h3
    have hX := cnt_pos_ofFn m X
    have hY := cnt_pos_ofFn n Y
    have hX' := cnt_lt_ofFn m X
    have hY' := cnt_lt_ofFn n Y
    simp only [Nonempt, ← hX, ← hY] at h1
    simp only [Proper, ← hX', ← hY'] at h2
    have := h _ _ (by simp) (by simp) ((top_ofFn m n A X Y).mpr h3)
    omega
  · intro h U V hU hV ht
    obtain ⟨X, rfl⟩ := exists_ofFn m U hU
    obtain ⟨Y, rfl⟩ := exists_ofFn n V hV
    have ho := (top_ofFn m n A X Y).mp ht
    have hX := cnt_le (List.ofFn X)
    have hY := cnt_le (List.ofFn Y)
    simp only [List.length_ofFn] at hX hY
    by_cases a : Nonempt X Y
    · by_cases b : Proper X Y
      · exact absurd ho (h X Y a b)
      · simp only [Proper, ← cnt_lt_ofFn] at b
        omega
    · simp only [Nonempt, ← cnt_pos_ofFn] at a
      omega

theorem s_eq (m n : Nat) : (s m n : Int) = S (cloths m n) (fun B => if strong m n B then 1 else 0) := by
  classical
  rw [cloths_eq, S_map, s]
  generalize allCloths m n = L
  induction L with
  | nil => simp
  | cons A L ih =>
    have := strong_rows m n A
    by_cases h : HangsTogether A
    · have h' := this.mpr h
      simp [h, h', ← ih]; omega
    · have h' : strong m n (rows A) = false := by simpa [h] using this
      simp [h, h', ← ih]

/-! ### The recurrence -/

theorem gam_sum (i j : Nat) : S (cloths i j) (gam i j) = signed i j := by
  by_cases hj : j = 0
  · subst hj
    have : ∀ (x : Int) (i : Nat), S (words [[]] i) (fun _ : List (List Bool) => x) = x := by
      intro x i
      induction i with
      | zero => simp [words]
      | succ i ih => rw [S_words_succ]; simp [ih]
    simp only [signed, cloths, masks, words]
    exact this _ i
  · by_cases hi : i = 0
    · subst hi; simp [gam, signed, cloths, words, hj]
    · simp only [signed, hi, hj, ite_false, s_eq, ← S_neg]
      apply S_congr
      intro B _
      cases h : strong i j B <;> simp [gam, hi, hj, h]

/-- **The recurrence.** For `(m, n) ≠ (0, 0)`,
`∑_{i ≤ m} ∑_{j ≤ n} C(m,i) C(n,j) signed(i,j) 2^((m-i)(n-j)) = 0`. -/
theorem recurrence (m n : Nat) (h : 0 < m + n) :
    sumTo (m+1) (fun i => sumTo (n+1) (fun j =>
      (choose m i : Int) * (choose n j : Int) * signed i j * 2 ^ ((m - i) * (n - j)))) = 0 := by
  have h1 : S (cloths m n) (fun A => S (masks m) (fun M => S (masks n) (fun T =>
      if top M T A then gam (cnt M) (cnt T) (sub M T A) else 0))) = 0 := by
    refine (S_congr ?_).trans (S_zero (cloths m n))
    intro A hA
    have := (mem_cloths m n A).mp hA
    exact key m n A this.1 this.2 h
  rw [S_swap] at h1
  have h2 : S (masks m) (fun M => S (cloths m n) (fun A => S (masks n) (fun T =>
      if top M T A then gam (cnt M) (cnt T) (sub M T A) else 0)))
      = S (masks m) (fun M => S (masks n) (fun T =>
          2 ^ ((m - cnt M) * (n - cnt T)) * signed (cnt M) (cnt T))) := by
    apply S_congr
    intro M hM
    have hM := (mem_masks _ _).mp hM
    rw [S_swap]
    apply S_congr
    intro T hT
    have hT := (mem_masks _ _).mp hT
    rw [cloth_split m n M T hM hT, gam_sum, cnt_neg, cnt_neg, hM, hT]
  rw [h2] at h1
  have h3 : ∀ M, S (masks n) (fun T => 2 ^ ((m - cnt M) * (n - cnt T)) * signed (cnt M) (cnt T))
      = (fun i => sumTo (n+1) (fun j => (choose n j : Int) * (2 ^ ((m - i) * (n - j)) * signed i j))) (cnt M) :=
    fun M => S_masks_cnt n (fun j => 2 ^ ((m - cnt M) * (n - j)) * signed (cnt M) j)
  rw [S_congr (fun M _ => h3 M),
    S_masks_cnt m (fun i => sumTo (n+1) (fun j => (choose n j : Int) * (2 ^ ((m - i) * (n - j)) * signed i j)))] at h1
  rw [← h1]
  apply sumTo_congr
  intro i _
  have mulsum : ∀ (x : Int) (k : Nat) (f : Nat → Int), x * sumTo k f = sumTo k (fun j => x * f j) := by
    intro x k f
    induction k with
    | zero => simp [sumTo]
    | succ k ih => simp [sumTo, Int.mul_add, ih]
  rw [mulsum]
  apply sumTo_congr
  intro j _
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- The same with the corner `(0, 0)`, where the sum is 1. -/
theorem recurrence_all (m n : Nat) :
    sumTo (m+1) (fun i => sumTo (n+1) (fun j =>
      (choose m i : Int) * (choose n j : Int) * signed i j * 2 ^ ((m - i) * (n - j))))
      = if m = 0 ∧ n = 0 then 1 else 0 := by
  by_cases h : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [sumTo, choose, signed]
  · rw [recurrence m n (by omega)]; simp [h]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, choose_eq_zero]

/-- A program for `signed`: solve the recurrence for its last term. `k` is fuel. -/
def solve : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | k+1, m, n =>
    if n = 0 then (-1) ^ m else if m = 0 then (-1) ^ n else
    - (sumTo m (fun i => sumTo (n+1) (fun j =>
          (choose m i : Int) * (choose n j : Int) * solve k i j * 2 ^ ((m - i) * (n - j))))
       + sumTo n (fun j => (choose n j : Int) * solve k m j))

theorem solve_eq (k m n : Nat) (h : m + n < k) : solve k m n = signed m n := by
  induction k generalizing m n with
  | zero => omega
  | succ k ih =>
    by_cases hn : n = 0
    · simp [solve, signed, hn]
    · by_cases hm : m = 0
      · simp [solve, signed, hn, hm]
      · have r := recurrence m n (by omega)
        rw [sumTo] at r
        have last : sumTo (n+1) (fun j => (choose m m : Int) * (choose n j : Int) * signed m j * 2 ^ ((m - m) * (n - j)))
            = sumTo n (fun j => (choose n j : Int) * solve k m j) + signed m n := by
          rw [sumTo]
          congr 1
          · apply sumTo_congr
            intro j hj
            rw [ih m j (by omega)]; simp [choose_self]
          · simp [choose_self]
        have first : sumTo m (fun i => sumTo (n+1) (fun j =>
            (choose m i : Int) * (choose n j : Int) * signed i j * 2 ^ ((m - i) * (n - j))))
            = sumTo m (fun i => sumTo (n+1) (fun j =>
            (choose m i : Int) * (choose n j : Int) * solve k i j * 2 ^ ((m - i) * (n - j)))) := by
          apply sumTo_congr
          intro i hi
          apply sumTo_congr
          intro j hj
          rw [ih i j (by omega)]
        rw [last, first] at r
        simp only [solve, hn, hm, ite_false]
        omega

/-- **`s` is computed by the recurrence**, for all `m, n ≥ 1`. -/
theorem s_computed (m n : Nat) (hm : 0 < m) (hn : 0 < n) : (s m n : Int) = - solve (m+n+1) m n := by
  rw [solve_eq _ _ _ (by omega)]
  simp [signed, Nat.ne_of_gt hm, Nat.ne_of_gt hn]

/-- The recurrence has only one solution with the given border. -/
theorem recurrence_unique (d : Nat → Nat → Int) (h0 : ∀ i, d i 0 = (-1) ^ i) (h1 : ∀ j, d 0 j = (-1) ^ j)
    (hr : ∀ m n, 0 < m → 0 < n → sumTo (m+1) (fun i => sumTo (n+1) (fun j =>
      (choose m i : Int) * (choose n j : Int) * d i j * 2 ^ ((m - i) * (n - j)))) = 0)
    (m n : Nat) (hm : 0 < m) (hn : 0 < n) : (s m n : Int) = - d m n := by
  have main : ∀ k m n, m + n < k → d m n = signed m n := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro m n h
      by_cases hn : n = 0
      · simp [signed, hn, h0]
      · by_cases hm : m = 0
        · simp [signed, hn, hm, h1]
        · have r := recurrence m n (by omega)
          have r' := hr m n (by omega) (by omega)
          rw [sumTo, sumTo] at r r'
          have e1 : sumTo m (fun i => sumTo (n+1) (fun j =>
              (choose m i : Int) * (choose n j : Int) * d i j * 2 ^ ((m - i) * (n - j))))
              = sumTo m (fun i => sumTo (n+1) (fun j =>
              (choose m i : Int) * (choose n j : Int) * signed i j * 2 ^ ((m - i) * (n - j)))) := by
            apply sumTo_congr
            intro i hi
            apply sumTo_congr
            intro j hj
            rw [ih i j (by omega)]
          have e2 : sumTo n (fun j => (choose m m : Int) * (choose n j : Int) * d m j * 2 ^ ((m - m) * (n - j)))
              = sumTo n (fun j => (choose m m : Int) * (choose n j : Int) * signed m j * 2 ^ ((m - m) * (n - j))) := by
            apply sumTo_congr
            intro j hj
            rw [ih m j (by omega)]
          rw [e1, e2] at r'
          simp [choose_self] at r r'
          omega
  rw [main (m+n+1) m n (by omega)]
  simp [signed, Nat.ne_of_gt hm, Nat.ne_of_gt hn]

end Cloth.Rec
