import Cloth.Defs
/-! Finite sums over lists, words over an alphabet, masks and Pascal binomials. Core Lean only. -/
namespace Cloth.Rec

/-- Sum of `f` over a list. -/
def S {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum

@[simp] theorem S_nil {α : Type} (f : α → Int) : S [] f = 0 := rfl
@[simp] theorem S_cons {α : Type} (a : α) (L : List α) (f : α → Int) :
    S (a :: L) f = f a + S L f := by simp [S]
theorem S_append {α : Type} (L M : List α) (f : α → Int) :
    S (L ++ M) f = S L f + S M f := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Int.add_assoc]
theorem S_map {α β : Type} (g : α → β) (L : List α) (f : β → Int) :
    S (L.map g) f = S L (fun a => f (g a)) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]
theorem S_flatMap {α β : Type} (g : α → List β) (L : List α) (f : β → Int) :
    S (L.flatMap g) f = S L (fun a => S (g a) f) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, S_append]
theorem S_congr {α : Type} {L : List α} {f g : α → Int} (h : ∀ a ∈ L, f a = g a) :
    S L f = S L g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [S_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
theorem S_add {α : Type} (L : List α) (f g : α → Int) :
    S L (fun a => f a + g a) = S L f + S L g := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [S_cons, ih]; omega
theorem S_mul {α : Type} (L : List α) (c : Int) (f : α → Int) :
    S L (fun a => c * f a) = c * S L f := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [S_cons, ih, Int.mul_add]
theorem S_neg {α : Type} (L : List α) (f : α → Int) :
    S L (fun a => - f a) = - S L f := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [S_cons, ih]; omega
theorem S_zero {α : Type} (L : List α) : S L (fun _ => 0) = 0 := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]
theorem S_swap {α β : Type} (L : List α) (M : List β) (f : α → β → Int) :
    S L (fun a => S M (fun b => f a b)) = S M (fun b => S L (fun a => f a b)) := by
  induction L with
  | nil => simp [S_zero]
  | cons a L ih => simp only [S_cons, ih, S_add]

/-- All words of length `k` with letters from `L`. -/
def words {α : Type} (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => L.flatMap (fun a => (words L k).map (a :: ·))

theorem S_words_succ {α : Type} (L : List α) (k : Nat) (f : List α → Int) :
    S (words L (k+1)) f = S L (fun a => S (words L k) (fun w => f (a :: w))) := by
  simp [words, S_flatMap, S_map]

theorem mem_words {α : Type} (L : List α) (k : Nat) (w : List α) :
    w ∈ words L k ↔ w.length = k ∧ ∀ a ∈ w, a ∈ L := by
  induction k generalizing w with
  | zero => 
    simp only [words, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.length_eq_zero_iff.mp h
  | succ k ih =>
    simp only [words, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩
      have := (ih v).mp hv
      refine ⟨by simp [this.1], ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact this.2 b hb
    · rintro ⟨hl, hm⟩
      cases w with
      | nil => simp at hl
      | cons a v =>
        exact ⟨a, hm a (by simp), v, (ih v).mpr ⟨by simpa using hl, fun b hb => hm b (by simp [hb])⟩, rfl⟩

/-- The two letters. -/
def B2 : List Bool := [true, false]
theorem S_B2 (f : Bool → Int) : S B2 f = f true + f false := by simp [B2]
theorem mem_B2 (b : Bool) : b ∈ B2 := by cases b <;> simp [B2]

/-- All masks (subsets, written as rows of Booleans) of `k` things. -/
def masks (k : Nat) : List (List Bool) := words B2 k

theorem mem_masks (k : Nat) (w : List Bool) : w ∈ masks k ↔ w.length = k := by
  simp [masks, mem_words, mem_B2]
theorem S_masks_zero (f : List Bool → Int) : S (masks 0) f = f [] := by simp [masks, words]
theorem S_masks_succ (k : Nat) (f : List Bool → Int) :
    S (masks (k+1)) f = S (masks k) (fun w => f (true :: w)) + S (masks k) (fun w => f (false :: w)) := by
  simp only [masks, S_words_succ, S_B2]

/-- A sum over masks with one supporting point. -/
theorem S_masks_single (k : Nat) (w0 : List Bool) (h : w0.length = k) (x : Int) :
    S (masks k) (fun w => if w = w0 then x else 0) = x := by
  induction k generalizing w0 with
  | zero =>
    have : w0 = [] := List.length_eq_zero_iff.mp h
    simp [S_masks_zero, this]
  | succ k ih =>
    cases w0 with
    | nil => simp at h
    | cons a v =>
      have hv : v.length = k := by simpa using h
      rw [S_masks_succ]
      cases a <;> simp [ih v hv, S_zero]

/-- Number of chosen things. -/
def cnt : List Bool → Nat
  | [] => 0
  | true :: w => cnt w + 1
  | false :: w => cnt w

theorem cnt_le (w : List Bool) : cnt w ≤ w.length := by
  induction w with
  | nil => simp [cnt]
  | cons a w ih => cases a <;> simp [cnt] <;> omega

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => simp [choose]
  | succ n ih => cases k with
    | zero => omega
    | succ k => simp [choose, ih k (by omega), ih (k+1) (by omega)]

/-- `f 0 + ... + f (k-1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k+1, f => sumTo k f + f k

theorem sumTo_congr (k : Nat) (f g : Nat → Int) (h : ∀ i < k, f i = g i) : sumTo k f = sumTo k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumTo]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]
theorem sumTo_add (k : Nat) (f g : Nat → Int) : sumTo k (fun i => f i + g i) = sumTo k f + sumTo k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumTo, ih]; omega
theorem sumTo_succ_left (k : Nat) (f : Nat → Int) : sumTo (k+1) f = f 0 + sumTo k (fun i => f (i+1)) := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih => rw [sumTo, ih]; simp only [sumTo]; omega

/-- Summing over masks a function of the size only. -/
theorem S_masks_cnt (k : Nat) (g : Nat → Int) :
    S (masks k) (fun w => g (cnt w)) = sumTo (k+1) (fun i => (choose k i : Int) * g i) := by
  induction k generalizing g with
  | zero => simp [S_masks_zero, cnt, sumTo, choose]
  | succ k ih =>
    rw [S_masks_succ]
    simp only [cnt]
    rw [ih (fun i => g (i+1)), ih g, sumTo_succ_left (k+1)]
    have e : ∀ i, ((choose (k+1) (i+1) : Nat) : Int) * g (i+1)
        = (choose k i : Int) * g (i+1) + (choose k (i+1) : Int) * g (i+1) := by
      intro i; simp [choose, Int.add_mul]
    simp only [e, sumTo_add]
    have z : sumTo (k+1) (fun i => (choose k (i+1) : Int) * g (i+1))
        = sumTo k (fun i => (choose k (i+1) : Int) * g (i+1)) := by
      simp [sumTo, choose_eq_zero k (k+1) (by omega)]
    rw [z, sumTo_succ_left k (fun i => (choose k i : Int) * g i)]
    simp only [choose_zero]
    omega

end Cloth.Rec
