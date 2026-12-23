import Cloth.Recurrence.Count
/-! The combinatorial heart: the smallest top set of a cloth. -/
namespace Cloth.Rec

/-- "Hangs together", for a cloth given as a list of `i` rows of length `j`: the only top sets are
the empty one and the full one. -/
def strong (i j : Nat) (B : List (List Bool)) : Bool :=
  (masks i).all fun U => (masks j).all fun V =>
    !(top U V B) || (cnt U + cnt V == 0) || (cnt U == i && cnt V == j)

theorem strong_iff (i j : Nat) (B : List (List Bool)) : strong i j B = true ↔
    ∀ U V : List Bool, U.length = i → V.length = j → top U V B = true →
      cnt U + cnt V = 0 ∨ (cnt U = i ∧ cnt V = j) := by
  simp only [strong, List.all_eq_true, mem_masks]
  constructor
  · intro h U V hU hV ht
    have := h U hU V hV
    simp [ht] at this
    omega
  · intro h U hU V hV
    cases ht : top U V B
    · simp
    · have := h U V hU hV ht
      simp
      omega

/-- Put a mask on the threads chosen by `S` back into a mask on all threads. -/
def expand : List Bool → List Bool → List Bool
  | true :: S, u :: U => u :: expand S U
  | false :: S, U => false :: expand S U
  | _, _ => []

theorem length_pick {α : Type} (M : List Bool) (w : List α) (h : M.length = w.length) :
    (pick M w).length = cnt M := by
  induction M generalizing w with
  | nil => simp [pick, cnt]
  | cons a M ih =>
    cases w with
    | nil => simp at h
    | cons x w => 
      have h' : M.length = w.length := by simpa using h
      cases a <;> simp [pick, cnt, ih w h']

theorem mem_pick {α : Type} (M : List Bool) (w : List α) (x : α) (h : x ∈ pick M w) : x ∈ w := by
  induction M generalizing w with
  | nil => simp [pick] at h
  | cons a M ih =>
    cases w with
    | nil => cases a <;> simp [pick] at h
    | cons y w =>
      cases a
      · simp only [pick] at h; exact List.mem_cons_of_mem _ (ih w h)
      · simp only [pick, List.mem_cons] at h
        rcases h with rfl | h
        · simp
        · exact List.mem_cons_of_mem _ (ih w h)

theorem expand_facts (M U : List Bool) (h : U.length = cnt M) :
    (expand M U).length = M.length ∧ cnt (expand M U) = cnt U ∧ leb (expand M U) M = true := by
  induction M generalizing U with
  | nil => 
    have : U = [] := List.length_eq_zero_iff.mp (by simpa [cnt] using h)
    subst this; simp [expand, cnt, leb]
  | cons a M ih =>
    cases a
    · have := ih U (by simpa [cnt] using h)
      simp [expand, cnt, leb, this]
    · cases U with
      | nil => simp [cnt] at h
      | cons u U =>
        have := ih U (by simpa [cnt] using h)
        cases u <;> simp [expand, cnt, leb, this]

theorem expand_pick (M M' : List Bool) (h : M'.length = M.length) (hl : leb M' M = true) :
    expand M (pick M M') = M' := by
  induction M generalizing M' with
  | nil => 
    have : M' = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; simp [expand]
  | cons a M ih =>
    cases M' with
    | nil => simp at h
    | cons b M' =>
      have h' : M'.length = M.length := by simpa using h
      cases a <;> cases b <;> simp [leb] at hl <;> simp [pick, expand, ih M' h' hl]

theorem leb_cnt (M' M : List Bool) (h : M'.length = M.length) (hl : leb M' M = true) :
    cnt M' ≤ cnt M ∧ (cnt M' = cnt M → M' = M) := by
  induction M generalizing M' with
  | nil =>
    have : M' = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; simp
  | cons a M ih =>
    cases M' with
    | nil => simp at h
    | cons b M' =>
      have h' : M'.length = M.length := by simpa using h
      cases a <;> cases b <;> simp [leb] at hl <;> have := ih M' h' hl <;> simp [cnt] <;>
        first | exact this | (constructor <;> omega) 

theorem in_expand (T V r : List Bool) (h : r.length = T.length) (hV : V.length = cnt T)
    (hl : leb (neg T) r = true) : leb (neg (expand T V)) r = leb (neg V) (pick T r) := by
  induction T generalizing V r with
  | nil =>
    have : V = [] := List.length_eq_zero_iff.mp (by simpa [cnt] using hV)
    subst this; simp [expand, leb]
  | cons a T ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have h' : r.length = T.length := by simpa using h
      cases a
      · simp [leb] at hl
        simp [expand, leb, pick, hl.1, ih V r h' (by simpa [cnt] using hV) hl.2]
      · simp [leb] at hl
        cases V with
        | nil => simp [cnt] at hV
        | cons v V => simp [expand, leb, pick, ih V r h' (by simpa [cnt] using hV) hl]

theorem out_expand (T V r : List Bool) (h : r.length = T.length) (hV : V.length = cnt T) :
    leb (expand T V) (neg r) = leb V (neg (pick T r)) := by
  induction T generalizing V r with
  | nil =>
    have : V = [] := List.length_eq_zero_iff.mp (by simpa [cnt] using hV)
    subst this; simp [expand, leb]
  | cons a T ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have h' : r.length = T.length := by simpa using h
      cases a
      · simp [expand, leb, pick, ih V r h' (by simpa [cnt] using hV)]
      · cases V with
        | nil => simp [cnt] at hV
        | cons v V => simp [expand, leb, pick, ih V r h' (by simpa [cnt] using hV)]

theorem leb_trans (a b c : List Bool) (h : a.length = b.length) (h' : b.length = c.length)
    (h1 : leb a b = true) (h2 : leb b c = true) : leb a c = true := by
  induction a generalizing b c with
  | nil => simp [leb]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      cases c with
      | nil => simp at h'
      | cons z c =>
        simp [leb] at h1 h2 ⊢
        refine ⟨?_, ih b c (by simpa using h) (by simpa using h') h1.2 h2.2⟩
        cases x <;> cases y <;> cases z <;> simp_all

/-- Top sets inside `(M, T)` are the top sets of the cloth on `(M, T)`. -/
theorem top_expand (n : Nat) (M T : List Bool) (A : List (List Bool)) (U V : List Bool)
    (hA : ∀ r ∈ A, r.length = n) (hM : M.length = A.length) (hT : T.length = n)
    (hU : U.length = cnt M) (hV : V.length = cnt T) (ht : top M T A = true) :
    top (expand M U) (expand T V) A = top U V (sub M T A) := by
  induction M generalizing A U with
  | nil =>
    have : U = [] := List.length_eq_zero_iff.mp (by simpa [cnt] using hU)
    subst this; simp [expand, top]
  | cons a M ih =>
    cases A with
    | nil => simp at hM
    | cons r A =>
      have hr : r.length = T.length := by rw [hT]; exact hA r (by simp)
      have hA' : ∀ r ∈ A, r.length = n := fun r h => hA r (by simp [h])
      have hM' : M.length = A.length := by simpa using hM
      cases a
      · simp [top] at ht
        have e := ih A U hA' hM' (by simpa [cnt] using hU) ht.2
        have f := expand_facts T V hV
        have g : leb (expand T V) (neg r) = true :=
          leb_trans _ T _ f.1 (by simp [hr]) f.2.2 ht.1
        simp only [expand, top, g, Bool.true_and, e]
        simp [sub, pick]
      · simp [top] at ht
        cases U with
        | nil => simp [cnt] at hU
        | cons u U =>
          have e := ih A U hA' hM' (by simpa [cnt] using hU) ht.2
          cases u
          · simp only [expand, top, out_expand T V r hr hV, e]
            simp [sub, pick, top]
          · simp only [expand, top, in_expand T V r hr hV ht.1, e]
            simp [sub, pick, top]

/-- Intersection of masks. -/
def inter (a b : List Bool) : List Bool := List.zipWith (· && ·) a b

theorem inter_facts (a b : List Bool) (h : a.length = b.length) :
    (inter a b).length = a.length ∧ leb (inter a b) a = true ∧ leb (inter a b) b = true := by
  induction a generalizing b with
  | nil => simp [inter, leb]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have := ih b (by simpa using h)
      simp only [inter] at this
      cases x <;> cases y <;> simp [inter, leb, this]

theorem leb_inter (t a b : List Bool) (h : a.length = b.length) (h' : t.length = a.length) :
    leb t (inter a b) = (leb t a && leb t b) := by
  induction t generalizing a b with
  | nil => simp [leb]
  | cons x t ih =>
    cases a with
    | nil => simp at h'
    | cons y a =>
      cases b with
      | nil => simp at h
      | cons z b =>
        have := ih a b (by simpa using h) (by simpa using h')
        simp only [inter] at this
        cases x <;> cases y <;> cases z <;> simp [inter, leb, this]

theorem in_inter (T T' r : List Bool) (h : T.length = r.length) (h' : T'.length = r.length)
    (h1 : leb (neg T) r = true) (h2 : leb (neg T') r = true) : leb (neg (inter T T')) r = true := by
  induction r generalizing T T' with
  | nil =>
    have : T = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; simp [inter, leb]
  | cons b r ih =>
    cases T with
    | nil => simp at h
    | cons x T =>
      cases T' with
      | nil => simp at h'
      | cons y T' =>
        simp [leb] at h1 h2
        have := ih T T' (by simpa using h) (by simpa using h') h1.2 h2.2
        simp only [inter] at this
        cases x <;> cases y <;> cases b <;> simp_all [inter, leb]

/-- The intersection of two top sets is a top set. -/
theorem top_inter (n : Nat) (M T M' T' : List Bool) (A : List (List Bool))
    (hA : ∀ r ∈ A, r.length = n) (hM : M.length = A.length) (hM' : M'.length = A.length)
    (hT : T.length = n) (hT' : T'.length = n)
    (h : top M T A = true) (h' : top M' T' A = true) : top (inter M M') (inter T T') A = true := by
  induction A generalizing M M' with
  | nil =>
    have : M = [] := List.length_eq_zero_iff.mp (by simpa using hM)
    subst this; simp [inter, top]
  | cons r A ih =>
    cases M with
    | nil => simp at hM
    | cons a M =>
      cases M' with
      | nil => simp at hM'
      | cons b M' =>
        have hr : r.length = n := hA r (by simp)
        have hrec := ih M M' (fun r h => hA r (by simp [h])) (by simpa using hM) (by simpa using hM')
        have f := inter_facts T T' (by omega)
        have g1 : leb T (neg r) = true → leb (inter T T') (neg r) = true := fun q =>
          leb_trans _ T _ f.1 (by simp; omega) f.2.1 q
        have g2 : leb T' (neg r) = true → leb (inter T T') (neg r) = true := fun q =>
          leb_trans _ T' _ (by omega) (by simp; omega) f.2.2 q
        have g3 := in_inter T T' r (by omega) (by omega)
        cases a <;> cases b <;> simp [top] at h h' <;>
          have q := hrec h.2 h'.2 <;> simp only [inter] at q g1 g2 g3 ⊢ <;> simp [top, q]
        · exact g1 h.1
        · exact g1 h.1
        · exact g2 h'.1
        · exact g3 h.1 h'.1

theorem disj_row (T T' r : List Bool) (h : T.length = r.length) (h' : T'.length = r.length)
    (h1 : leb (neg T) r = true) (h2 : leb T' (neg r) = true) (hi : cnt (inter T T') = 0) : cnt T' = 0 := by
  induction r generalizing T T' with
  | nil =>
    have : T' = [] := List.length_eq_zero_iff.mp (by simpa using h')
    subst this; rfl
  | cons b r ih =>
    cases T with
    | nil => simp at h
    | cons x T =>
      cases T' with
      | nil => simp at h'
      | cons y T' =>
        simp [leb] at h1 h2
        have := ih T T' (by simpa using h) (by simpa using h') h1.2 h2.2
        simp only [inter] at this
        cases x <;> cases y <;> cases b <;> simp_all [inter, cnt]

/-- Two disjoint top sets cannot have a warp in the first and a weft in the second. -/
theorem top_disj (n : Nat) (M T M' T' : List Bool) (A : List (List Bool))
    (hA : ∀ r ∈ A, r.length = n) (hM : M.length = A.length) (hM' : M'.length = A.length)
    (hT : T.length = n) (hT' : T'.length = n)
    (h : top M T A = true) (h' : top M' T' A = true)
    (h1 : cnt (inter M M') = 0) (h2 : cnt (inter T T') = 0) : cnt M = 0 ∨ cnt T' = 0 := by
  induction A generalizing M M' with
  | nil =>
    have : M = [] := List.length_eq_zero_iff.mp (by simpa using hM)
    subst this; simp [cnt]
  | cons r A ih =>
    cases M with
    | nil => simp at hM
    | cons a M =>
      cases M' with
      | nil => simp at hM'
      | cons b M' =>
        have hr : r.length = n := hA r (by simp)
        have hrec := ih M M' (fun r h => hA r (by simp [h])) (by simpa using hM) (by simpa using hM')
        cases a <;> cases b <;> simp [top] at h h' <;> simp [inter, cnt] at h1
        · simpa [cnt] using hrec h.2 h'.2 (by simpa [inter] using h1)
        · simpa [cnt] using hrec h.2 h'.2 (by simpa [inter] using h1)
        · exact Or.inr (disj_row T T' r (by omega) (by omega) h.1 h'.1 h2)

/-- `(M, T)` contains no other nonempty top set. -/
def Min (A : List (List Bool)) (M T : List Bool) : Prop :=
  ∀ M' T' : List Bool, M'.length = M.length → T'.length = T.length → leb M' M = true →
    leb T' T = true → top M' T' A = true → cnt M' + cnt T' = 0 ∨ (M' = M ∧ T' = T)

theorem strong_sub_iff (n : Nat) (M T : List Bool) (A : List (List Bool))
    (hA : ∀ r ∈ A, r.length = n) (hM : M.length = A.length) (hT : T.length = n)
    (ht : top M T A = true) : strong (cnt M) (cnt T) (sub M T A) = true ↔ Min A M T := by
  rw [strong_iff]
  constructor
  · intro h M' T' hM' hT' lM lT ht'
    have e1 := expand_pick M M' hM' lM
    have e2 := expand_pick T T' hT' lT
    have l1 := length_pick M M' hM'.symm
    have l2 := length_pick T T' hT'.symm
    have c1 := (expand_facts M _ l1).2.1
    have c2 := (expand_facts T _ l2).2.1
    have := top_expand n M T A _ _ hA hM hT l1 l2 ht
    rw [e1, e2, ht'] at this
    rw [e1] at c1
    rw [e2] at c2
    rcases h _ _ l1 l2 this.symm with h | h
    · left; omega
    · right
      exact ⟨(leb_cnt M' M hM' lM).2 (by omega), (leb_cnt T' T hT' lT).2 (by omega)⟩
  · intro h U V hU hV ht'
    have f1 := expand_facts M U hU
    have f2 := expand_facts T V hV
    rw [← top_expand n M T A U V hA hM hT hU hV ht] at ht'
    rcases h _ _ f1.1 f2.1 f1.2.2 f2.2.2 ht' with h | h
    · left; omega
    · right
      have a := congrArg cnt h.1
      have b := congrArg cnt h.2
      omega

/-- Every nonempty top set contains a minimal nonempty one. -/
theorem exists_min (n : Nat) (A : List (List Bool)) (k : Nat) : ∀ (M T : List Bool),
    M.length = A.length → T.length = n → top M T A = true → 0 < cnt M + cnt T → cnt M + cnt T ≤ k →
    ∃ M0 T0 : List Bool, M0.length = A.length ∧ T0.length = n ∧ top M0 T0 A = true ∧
      0 < cnt M0 + cnt T0 ∧ Min A M0 T0 := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro M T hM hT ht h0 hk
    by_cases hm : Min A M T
    · exact ⟨M, T, hM, hT, ht, h0, hm⟩
    · simp only [Min, Classical.not_forall] at hm
      obtain ⟨M', T', hM', hT', lM, lT, ht', hn⟩ := hm
      have a := leb_cnt M' M hM' lM
      have b := leb_cnt T' T hT' lT
      have hn' := not_or.mp hn
      refine ih M' T' (by omega) (by omega) ht' (by omega) ?_
      by_cases c1 : cnt M' = cnt M
      · by_cases c2 : cnt T' = cnt T
        · exact absurd ⟨a.2 c1, b.2 c2⟩ hn'.2
        · omega
      · omega

/-! ### Loose threads -/

/-- No thread chosen. -/
def zeros (n : Nat) : List Bool := List.replicate n false

@[simp] theorem zeros_length (n : Nat) : (zeros n).length = n := by simp [zeros]
theorem zeros_succ (n : Nat) : zeros (n+1) = false :: zeros n := rfl
theorem cnt_zeros (n : Nat) : cnt (zeros n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [zeros_succ, cnt] using ih
theorem eq_zeros (w : List Bool) (h : cnt w = 0) : w = zeros w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [cnt] at h
    simp only [List.length_cons, zeros_succ]
    rw [← ih h]
theorem zeros_leb (n : Nat) (w : List Bool) : leb (zeros n) w = true := by
  induction n generalizing w with
  | zero => simp [zeros, leb]
  | succ n ih => cases w <;> simp [zeros_succ, leb, ih]

/-- Which warps lie over every weft. -/
def looseW (A : List (List Bool)) : List Bool := A.map (fun r => leb (neg (zeros r.length)) r)
/-- Which wefts lie over every warp. -/
def looseV (n : Nat) : List (List Bool) → List Bool
  | [] => neg (zeros n)
  | r :: A => inter (neg r) (looseV n A)

theorem looseV_length (n : Nat) (A : List (List Bool)) (hA : ∀ r ∈ A, r.length = n) :
    (looseV n A).length = n := by
  induction A with
  | nil => simp [looseV]
  | cons r A ih =>
    have := ih (fun r h => hA r (by simp [h]))
    have h := hA r (by simp)
    simp [looseV, inter, this, h]

theorem leb_ones (T : List Bool) : leb T (neg (zeros T.length)) = true := by
  induction T with
  | nil => rfl
  | cons a T ih => simp [zeros_succ, leb, ih]

theorem top_warps (n : Nat) (M : List Bool) (A : List (List Bool)) (hA : ∀ r ∈ A, r.length = n)
    (hM : M.length = A.length) : top M (zeros n) A = leb M (looseW A) := by
  induction A generalizing M with
  | nil =>
    have : M = [] := List.length_eq_zero_iff.mp (by simpa using hM)
    subst this; simp [top, leb]
  | cons r A ih =>
    cases M with
    | nil => simp at hM
    | cons a M =>
      have := ih M (fun r h => hA r (by simp [h])) (by simpa using hM)
      have h := hA r (by simp)
      simp only [looseW] at this
      cases a <;> simp [top, leb, looseW, this, zeros_leb, h]

theorem top_wefts (n : Nat) (T : List Bool) (A : List (List Bool)) (hA : ∀ r ∈ A, r.length = n)
    (hT : T.length = n) : top (zeros A.length) T A = leb T (looseV n A) := by
  induction A with
  | nil => subst hT; simpa [top, zeros, looseV] using leb_ones T
  | cons r A ih =>
    have hA' : ∀ r ∈ A, r.length = n := fun r h => hA r (by simp [h])
    have := ih hA'
    have h := hA r (by simp)
    simp only [List.length_cons, zeros_succ, top, this, looseV]
    rw [leb_inter _ _ _ (by simp [h, looseV_length n A hA']) (by simp [h, hT])]

theorem signed_sum (n : Nat) (Z : List Bool) (h : Z.length = n) :
    S (masks n) (fun T => if leb T Z then (-1) ^ cnt T else 0) = if cnt Z = 0 then 1 else 0 := by
  induction Z generalizing n with
  | nil => subst h; simp [S_masks_zero, leb, cnt]
  | cons a Z ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : Z.length = n := by simpa using h
      rw [S_masks_succ]
      cases a
      · have z : S (masks n) (fun _ => (0 : Int)) = 0 := S_zero _
        simp [leb, cnt, z]
        exact ih n h'
      · have e : S (masks n) (fun w => if leb (true :: w) (true :: Z) = true then (-1 : Int) ^ cnt (true :: w) else 0)
            = - S (masks n) (fun w => if leb w Z then (-1) ^ cnt w else 0) := by
          rw [← S_neg]
          apply S_congr
          intro w _
          cases hw : leb w Z <;> simp [leb, cnt, hw, Int.pow_succ]
        rw [e]
        simp [leb, cnt]
        omega

/-! ### The weight, and why it sums to nothing over the top sets of a cloth -/

/-- Weight of a cloth: `(-1)^i` or `(-1)^j` when a kind of thread is missing, else minus one when it hangs together. -/
def gam (i j : Nat) (B : List (List Bool)) : Int :=
  if j = 0 then (-1) ^ i else if i = 0 then (-1) ^ j else if strong i j B then -1 else 0

theorem S_point (m n : Nat) (M0 : List Bool) (h : M0.length = m) (g : List Bool → Int) :
    S (masks m) (fun M => S (masks n) (fun T => if M = M0 then g T else 0)) = S (masks n) g := by
  rw [← S_masks_single m M0 h (S (masks n) g)]
  apply S_congr
  intro M _
  by_cases hM : M = M0 <;> simp [hM, S_zero]

/-- A two-sided top layer that hangs together. -/
def Q (A : List (List Bool)) (M T : List Bool) : Bool :=
  top M T A && (cnt M != 0) && (cnt T != 0) && strong (cnt M) (cnt T) (sub M T A)

theorem Q_iff (n : Nat) (M T : List Bool) (A : List (List Bool))
    (hA : ∀ r ∈ A, r.length = n) (hM : M.length = A.length) (hT : T.length = n) :
    Q A M T = true ↔ top M T A = true ∧ 0 < cnt M ∧ 0 < cnt T ∧ Min A M T := by
  simp only [Q, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
    exact ⟨a, by omega, by omega, (strong_sub_iff n M T A hA hM hT a).mp d⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨⟨a, by omega⟩, by omega⟩, (strong_sub_iff n M T A hA hM hT a).mpr d⟩

/-- A minimal top set with both kinds of thread meets every nonempty top set, and lies inside it. -/
theorem min_inside (n : Nat) (A : List (List Bool)) (hA : ∀ r ∈ A, r.length = n)
    (M T M' T' : List Bool) (hM : M.length = A.length) (hT : T.length = n)
    (hM' : M'.length = A.length) (hT' : T'.length = n)
    (ht : top M T A = true) (h1 : 0 < cnt M) (h2 : 0 < cnt T) (hm : Min A M T)
    (ht' : top M' T' A = true) (h0 : 0 < cnt M' + cnt T') : inter M M' = M ∧ inter T T' = T := by
  have fM := inter_facts M M' (by omega)
  have fT := inter_facts T T' (by omega)
  rcases hm _ _ fM.1 fT.1 fM.2.1 fT.2.1 (top_inter n M T M' T' A hA hM hM' hT hT' ht ht') with h | h
  · exfalso
    have a := top_disj n M T M' T' A hA hM hM' hT hT' ht ht' (by omega) (by omega)
    have cM : inter M' M = inter M M' := by
      unfold inter; rw [List.zipWith_comm]; congr; funext a b; exact Bool.and_comm _ _
    have cT : inter T' T = inter T T' := by
      unfold inter; rw [List.zipWith_comm]; congr; funext a b; exact Bool.and_comm _ _
    have b := top_disj n M' T' M T A hA hM' hM hT' hT ht' ht (by rw [cM]; omega) (by rw [cT]; omega)
    omega
  · exact h

/-- **The key fact, in numbers.** Exactly one of: some warp is loose on top, some weft is loose on top,
there is one two-sided top layer that hangs together. -/
theorem Q_sum (m n : Nat) (A : List (List Bool)) (hm : A.length = m) (hA : ∀ r ∈ A, r.length = n)
    (h0 : 0 < m + n) :
    S (masks m) (fun M => S (masks n) (fun T => if Q A M T then 1 else 0))
      = (if cnt (looseV n A) = 0 then 1 else 0) + (if cnt (looseW A) = 0 then 1 else 0) - 1 := by
  subst hm
  have lV := looseV_length n A hA
  have lW : (looseW A).length = A.length := by simp [looseW]
  have lebrefl : ∀ w : List Bool, leb w w = true := by
    intro w; induction w with
    | nil => rfl
    | cons a w ih => simp [leb, ih]
  have tV : top (zeros A.length) (looseV n A) A = true := by rw [top_wefts n _ A hA lV]; exact lebrefl _
  have tW : top (looseW A) (zeros n) A = true := by rw [top_warps n _ A hA lW]; exact lebrefl _
  have ci : ∀ (a b : List Bool), a.length = b.length → cnt (inter a b) ≤ cnt b := by
    intro a b h
    have f := inter_facts a b h
    exact (leb_cnt _ _ (by omega) f.2.2).1
  -- a loose thread excludes a two-sided layer
  have noQ : (0 < cnt (looseV n A) ∨ 0 < cnt (looseW A)) →
      S (masks A.length) (fun M => S (masks n) (fun T => if Q A M T then 1 else 0)) = 0 := by
    intro h
    refine (S_congr ?_).trans (S_zero (masks A.length))
    intro M hM
    refine (S_congr ?_).trans (S_zero (masks n))
    intro T hT
    have hM := (mem_masks _ _).mp hM
    have hT := (mem_masks _ _).mp hT
    have : Q A M T ≠ true := by
      intro q
      obtain ⟨a, b, c, d⟩ := (Q_iff n M T A hA hM hT).mp q
      rcases h with h | h
      · have := (min_inside n A hA M T _ _ hM hT (by simp) lV a b c d tV (by omega)).1
        have k := ci M (zeros A.length) (by simp [hM])
        rw [this, cnt_zeros] at k; omega
      · have := (min_inside n A hA M T _ _ hM hT lW (by simp) a b c d tW (by omega)).2
        have k := ci T (zeros n) (by simp [hT])
        rw [this, cnt_zeros] at k; omega
    simp [this]
  by_cases v0 : cnt (looseV n A) = 0
  · by_cases w0 : cnt (looseW A) = 0
    · -- no loose thread: the smallest nonempty top set
      have ones : ∀ k, cnt (neg (zeros k)) = k := by intro k; rw [cnt_neg, cnt_zeros]; simp
      have full : ∀ (A : List (List Bool)), (∀ r ∈ A, r.length = n) →
          top (neg (zeros A.length)) (neg (zeros n)) A = true := by
        intro A hA
        induction A with
        | nil => simp [zeros, top]
        | cons r A ih =>
          have nn : neg (neg (zeros n)) = zeros n := by simp [neg, zeros]
          simp [zeros_succ, top, ih (fun r h => hA r (by simp [h])), nn, zeros_leb]
      obtain ⟨M0, T0, hM0, hT0, t0, p0, m0⟩ := exists_min n A (A.length + n) _ _
        (by simp) (by simp) (full A hA) (by simp only [ones]; omega) (by simp only [ones]; omega)
      have cT : 0 < cnt T0 := by
        apply Nat.pos_of_ne_zero
        intro h
        have e := eq_zeros T0 h
        rw [hT0] at e
        rw [e, top_warps n _ A hA hM0] at t0
        have := (leb_cnt _ _ (by omega) t0).1
        omega
      have cM : 0 < cnt M0 := by
        apply Nat.pos_of_ne_zero
        intro h
        have e := eq_zeros M0 h
        rw [hM0] at e
        rw [e, top_wefts n _ A hA hT0] at t0
        have := (leb_cnt _ _ (by omega) t0).1
        omega
      have e : ∀ M ∈ masks A.length, S (masks n) (fun T => if Q A M T then (1 : Int) else 0)
          = S (masks n) (fun T => if M = M0 then (if T = T0 then 1 else 0) else 0) := by
        intro M hM
        apply S_congr
        intro T hT
        have hM := (mem_masks _ _).mp hM
        have hT := (mem_masks _ _).mp hT
        by_cases q : Q A M T = true
        · obtain ⟨a, b, c, d⟩ := (Q_iff n M T A hA hM hT).mp q
          have x := min_inside n A hA M T M0 T0 hM hT hM0 hT0 a b c d t0 p0
          have fM := inter_facts M M0 (by omega)
          have fT := inter_facts T T0 (by omega)
          rw [x.1] at fM
          rw [x.2] at fT
          rcases m0 M T (by omega) (by omega) fM.2.2 fT.2.2 a with h | h
          · omega
          · rw [ite_eq_left q, ite_eq_left h.1, ite_eq_left h.2]
        · by_cases h1 : M = M0
          · by_cases h2 : T = T0
            · subst h1 h2
              exact absurd ((Q_iff n M T A hA hM hT).mpr ⟨t0, cM, cT, m0⟩) q
            · simp [q, h2]
          · simp [q, h1]
      rw [S_congr e, S_point _ _ M0 hM0, S_masks_single n T0 hT0]
      simp [v0, w0]
    · rw [noQ (by omega)]; simp [v0, w0]
  · -- both kinds loose is impossible
    have w0 : cnt (looseW A) = 0 := by
      have a := ci (looseW A) (zeros A.length) (by simp [lW])
      have b := (inter_facts (zeros n) (looseV n A) (by simp [lV]))
      have b := (leb_cnt _ _ (by omega) b.2.1).1
      rw [cnt_zeros] at a b
      have := top_disj n _ _ _ _ A hA lW (by simp) (by simp) lV tW tV (by omega) (by omega)
      omega
    rw [noQ (by omega)]; simp [v0, w0]

/-- The weights of the top sets of any nonempty cloth add up to zero. -/
theorem key (m n : Nat) (A : List (List Bool)) (hm : A.length = m) (hA : ∀ r ∈ A, r.length = n)
    (h0 : 0 < m + n) :
    S (masks m) (fun M => S (masks n) (fun T =>
      if top M T A then gam (cnt M) (cnt T) (sub M T A) else 0)) = 0 := by
  have lV := looseV_length n A hA
  have lW : (looseW A).length = m := by simp [looseW, hm]
  have e : ∀ M ∈ masks m, S (masks n) (fun T =>
        if top M T A then gam (cnt M) (cnt T) (sub M T A) else 0)
      = S (masks n) (fun T => if M = zeros m then (if leb T (looseV n A) then (-1) ^ cnt T else 0) else 0)
        + (S (masks n) (fun T => if T = zeros n then (if leb M (looseW A) then (-1) ^ cnt M else 0) else 0)
        + (- S (masks n) (fun T => if M = zeros m then (if T = zeros n then 1 else 0) else 0)
        + (- S (masks n) (fun T => if Q A M T then 1 else 0)))) := by
    intro M hM
    have hM := (mem_masks _ _).mp hM
    rw [← S_neg, ← S_neg, ← S_add, ← S_add, ← S_add]
    apply S_congr
    intro T hT
    have hT := (mem_masks _ _).mp hT
    by_cases cM : cnt M = 0
    · have eM := eq_zeros M cM
      rw [hM] at eM
      have t : top M T A = leb T (looseV n A) := by rw [eM, ← hm]; exact top_wefts n T A hA hT
      have q : Q A M T = false := by simp [Q, cM]
      by_cases cT : cnt T = 0
      · have eT := eq_zeros T cT
        rw [hT] at eT
        have l1 : leb T (looseV n A) = true := by rw [eT]; exact zeros_leb _ _
        have l2 : leb M (looseW A) = true := by rw [eM]; exact zeros_leb _ _
        rw [t, q, l1, l2]
        simp [gam, cM, cT, ← eM, ← eT]
      · have nT : T ≠ zeros n := by intro h; rw [h, cnt_zeros] at cT; exact cT rfl
        rw [t, q]
        simp [gam, cM, cT, ← eM, nT]
    · have nM : M ≠ zeros m := by intro h; rw [h, cnt_zeros] at cM; exact cM rfl
      by_cases cT : cnt T = 0
      · have eT := eq_zeros T cT
        rw [hT] at eT
        have t : top M T A = leb M (looseW A) := by rw [eT]; exact top_warps n M A hA (by omega)
        have q : Q A M T = false := by simp [Q, cT]
        rw [t, q]
        simp [gam, cT, ← eT, nM]
      · have nT : T ≠ zeros n := by intro h; rw [h, cnt_zeros] at cT; exact cT rfl
        cases ht : top M T A <;> cases hs : strong (cnt M) (cnt T) (sub M T A) <;>
          simp [gam, Q, cM, cT, nM, nT, ht, hs]
  rw [S_congr e, S_add, S_add, S_add, S_neg, S_neg, S_point m n _ (by simp), S_point m n _ (by simp),
    signed_sum n _ lV, S_masks_single n _ (by simp), Q_sum m n A hm hA h0, S_congr (fun M _ => S_masks_single n _ (by simp) _),
    signed_sum m _ lW]
  omega

end Cloth.Rec
