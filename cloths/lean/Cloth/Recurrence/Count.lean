import Cloth.Recurrence.Sums
/-! Cloths as lists of rows, top sets, and how many cloths have a given top set. -/
namespace Cloth.Rec

/-- Pointwise `S ≤ T` for masks. -/
def leb : List Bool → List Bool → Bool
  | a :: S, b :: T => (!a || b) && leb S T
  | _, _ => true

/-- The entries of `w` chosen by a mask. -/
def pick {α : Type} : List Bool → List α → List α
  | true :: S, x :: w => x :: pick S w
  | false :: S, _ :: w => pick S w
  | _, _ => []

/-- The complementary mask. -/
def neg (w : List Bool) : List Bool := w.map not

@[simp] theorem neg_nil : neg [] = [] := rfl
@[simp] theorem neg_cons (a : Bool) (w : List Bool) : neg (a :: w) = (!a) :: neg w := rfl
@[simp] theorem neg_length (w : List Bool) : (neg w).length = w.length := by simp [neg]

theorem cnt_neg (w : List Bool) : cnt (neg w) = w.length - cnt w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have := cnt_le w
    cases a <;> simp [cnt, ih] <;> omega

/-- All cloths with `m` warps (rows) and `n` wefts; entry `true`: warp over weft. -/
def cloths (m n : Nat) : List (List (List Bool)) := words (masks n) m

theorem mem_cloths (m n : Nat) (A : List (List Bool)) :
    A ∈ cloths m n ↔ A.length = m ∧ ∀ r ∈ A, r.length = n := by
  simp [cloths, mem_words, mem_masks]

/-- The cloth left on the warps in `S` and wefts in `T`. -/
def sub (S T : List Bool) (A : List (List Bool)) : List (List Bool) := (pick S A).map (pick T)

/-- `top S T A`: the threads in `(S, T)` lie over all other threads where they cross. -/
def top : List Bool → List Bool → List (List Bool) → Bool
  | true :: S, T, r :: A => leb (neg T) r && top S T A
  | false :: S, T, r :: A => leb T (neg r) && top S T A
  | _, _, _ => true

theorem row_in (n : Nat) (T : List Bool) (h : T.length = n) (f : List Bool → Int) :
    S (masks n) (fun r => if leb (neg T) r then f (pick T r) else 0) = S (masks (cnt T)) f := by
  induction T generalizing n f with
  | nil => subst h; simp [S_masks_zero, cnt, leb, pick]
  | cons a T ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : T.length = n := by simpa using h
      cases a
      · simp [S_masks_succ, cnt, leb, pick, S_zero, ih n h']
      · simp [S_masks_succ, cnt, leb, pick, ih n h' (fun w => f (true :: w)),
          ih n h' (fun w => f (false :: w))]

theorem row_out (n : Nat) (T : List Bool) (h : T.length = n) (x : Int) :
    S (masks n) (fun r => if leb T (neg r) then x else 0) = 2 ^ cnt (neg T) * x := by
  induction T generalizing n with
  | nil => subst h; simp [S_masks_zero, cnt, leb]
  | cons a T ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : T.length = n := by simpa using h
      cases a
      · simp [S_masks_succ, cnt, leb, ih n h', Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]; omega
      · simp [S_masks_succ, cnt, leb, S_zero, ih n h']

/-- Summing over the cloths with top set `(S, T)` something that depends only on the cloth on top. -/
theorem cloth_split (m n : Nat) (M T : List Bool) (hM : M.length = m) (hT : T.length = n)
    (f : List (List Bool) → Int) :
    S (cloths m n) (fun A => if top M T A then f (sub M T A) else 0)
      = 2 ^ (cnt (neg M) * cnt (neg T)) * S (cloths (cnt M) (cnt T)) f := by
  induction M generalizing m f with
  | nil => subst hM; simp [cloths, words, cnt, top, sub, pick]
  | cons a M ih =>
    cases m with
    | zero => simp at hM
    | succ m =>
      have h' : M.length = m := by simpa using hM
      simp only [cloths, S_words_succ]
      cases a
      · have e : ∀ r, S (words (masks n) m) (fun A => if top (false :: M) T (r :: A) then
            f (sub (false :: M) T (r :: A)) else 0)
            = if leb T (neg r) then 2 ^ (cnt (neg M) * cnt (neg T)) * S (cloths (cnt M) (cnt T)) f else 0 := by
          intro r
          rw [← ih m h' f]
          cases hb : leb T (neg r) <;> simp [top, sub, pick, hb, S_zero, cloths]
        simp only [e]
        rw [row_out n T hT]
        simp only [neg_cons, Bool.not_false, cnt, cloths]
        rw [Nat.add_mul, Nat.one_mul, Int.pow_add]
        simp only [Int.mul_assoc, Int.mul_left_comm]
      · have e : ∀ r, S (words (masks n) m) (fun A => if top (true :: M) T (r :: A) then
            f (sub (true :: M) T (r :: A)) else 0)
            = if leb (neg T) r then (fun u => 2 ^ (cnt (neg M) * cnt (neg T)) *
                S (cloths (cnt M) (cnt T)) (fun B => f (u :: B))) (pick T r) else 0 := by
          intro r
          simp only []
          rw [← ih m h' (fun B => f (pick T r :: B))]
          cases hb : leb (neg T) r <;> simp [top, sub, pick, hb, S_zero, cloths]
        rw [S_congr (fun r _ => e r)]
        refine (row_in n T hT (fun u => 2 ^ (cnt (neg M) * cnt (neg T)) *
          S (cloths (cnt M) (cnt T)) (fun B => f (u :: B)))).trans ?_
        rw [S_mul]
        simp only [neg_cons, Bool.not_true, cnt, cloths, S_words_succ]

end Cloth.Rec
