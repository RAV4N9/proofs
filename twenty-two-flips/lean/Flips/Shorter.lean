import Flips.Closing
/- Why nothing shorter works for the triangle with sides 13, 14, 15: a plain count by the computer. -/
namespace Flips
open Lean.Grind

/-- `f n`, but `n` is worked out first: this only keeps the count cheap. -/
def first {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

theorem first_eq {α : Type} (n : Nat) (f : Nat → α) : first n f = f n := by cases n <;> rfl

/-- Deal the numbers of a list onto two piles, by whether they are even, and halve them. -/
def deal : List Nat → List Nat → List Nat → (List Nat → List Nat → Bool) → Bool
  | [], e, o, k => k e o
  | x :: l, e, o, k => first (Nat.div x 2) fun h =>
      match Nat.mod x 2 with
      | 0 => deal l (h :: e) o k
      | _ + 1 => deal l e (h :: o) k

/-- If all numbers of the list differ, dealing them onto two piles again and again ends in
piles of at most one. -/
def apart : Nat → List Nat → Bool
  | _, [] => true
  | _, [_] => true
  | 0, _ => false
  | n + 1, l => deal l [] [] fun e o => apart n e && apart n o

theorem deal_nodup (k : List Nat → List Nat → Bool) (hk : ∀ e o, k e o = true → e.Nodup ∧ o.Nodup) :
    ∀ l e o, deal l e o k = true → e.Nodup ∧ o.Nodup ∧ l.Nodup ∧
      ∀ x ∈ l, (x % 2 = 0 → x / 2 ∉ e) ∧ (x % 2 = 1 → x / 2 ∉ o) := by
  intro l
  induction l with
  | nil => intro e o h; exact ⟨(hk e o h).1, (hk e o h).2, List.nodup_nil, by simp⟩
  | cons x l ih =>
    intro e o h
    simp only [deal, first_eq] at h
    have two : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases two with t | t
    · rw [show Nat.mod x 2 = 0 from t] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ h
      rw [List.nodup_cons] at h1
      refine ⟨h1.2, h2, List.nodup_cons.2 ⟨fun m => ?_, h3⟩, fun y hy => ?_⟩
      · exact (h4 x m).1 t (List.mem_cons_self ..)
      · rcases List.mem_cons.1 hy with r | r
        · subst r; exact ⟨fun _ => h1.1, fun q => by omega⟩
        · exact ⟨fun q m => (h4 y r).1 q (List.mem_cons_of_mem _ m), (h4 y r).2⟩
    · rw [show Nat.mod x 2 = 0 + 1 from t] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ h
      rw [List.nodup_cons] at h2
      refine ⟨h1, h2.2, List.nodup_cons.2 ⟨fun m => ?_, h3⟩, fun y hy => ?_⟩
      · exact (h4 x m).2 t (List.mem_cons_self ..)
      · rcases List.mem_cons.1 hy with r | r
        · subst r; exact ⟨fun q => by omega, fun _ => h2.1⟩
        · exact ⟨(h4 y r).1, fun q m => (h4 y r).2 q (List.mem_cons_of_mem _ m)⟩

theorem apart_nodup : ∀ (n : Nat) (l : List Nat), apart n l = true → l.Nodup := by
  intro n
  induction n with
  | zero => intro l h; match l with
    | [] => simp
    | [_] => simp
    | _ :: _ :: _ => simp [apart] at h
  | succ n ih =>
    intro l h
    match l with
    | [] => simp
    | [_] => simp
    | x :: y :: l =>
      rw [apart] at h
      · exact (deal_nodup _ (fun e o k => by
          rw [Bool.and_eq_true] at k; exact ⟨ih e k.1, ih o k.2⟩) _ _ _ h).2.2.1
      all_goals simp

/-- Every recipe of `n` flips on `k` sides without undoing. -/
def words (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | n + 1 => (words k n).flatMap fun w =>
      ((List.finRange k).filter (fun y => w.head? != some y)).map fun y => y :: w

theorem noUndo_tail {S : Type} {x : S} {w : List S} (h : NoUndo (x :: w)) : NoUndo w := by
  cases w with
  | nil => trivial
  | cons y w => exact h.2

theorem noUndo_append {S : Type} (u v : List S) (h : NoUndo (u ++ v)) : NoUndo u ∧ NoUndo v := by
  induction u with
  | nil => exact ⟨trivial, h⟩
  | cons x u ih =>
    have := ih (noUndo_tail h)
    refine ⟨?_, this.2⟩
    cases u with
    | nil => trivial
    | cons y u => exact ⟨h.1, this.1⟩

theorem noUndo_snoc {S : Type} (w : List S) (x : S) (h : NoUndo w) (e : ∀ y, w.getLast? = some y → y ≠ x) :
    NoUndo (w ++ [x]) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    cases w with
    | nil => exact ⟨e a rfl, trivial⟩
    | cons b w => exact ⟨h.1, ih h.2 (fun y hy => e y (by simpa using hy))⟩

theorem noUndo_reverse {S : Type} (w : List S) (h : NoUndo w) : NoUndo w.reverse := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    rw [List.reverse_cons]
    refine noUndo_snoc _ _ (ih (noUndo_tail h)) ?_
    intro y hy
    cases w with
    | nil => simp at hy
    | cons b w =>
      simp at hy
      exact fun hh => h.1 (by rw [← hh, ← hy])

/-- The motion of a recipe, from the list of its mirrors. -/
def go {k : Nat} (m : Fin k → Turn Rat) (w : List (Fin k)) (X : Point Rat) : Point Rat :=
  w.foldr (fun s Y => (m s).on Y) X

theorem mem_words {k : Nat} : ∀ w : List (Fin k), NoUndo w → w ∈ words k w.length := by
  intro w
  induction w with
  | nil => intro _; exact List.mem_singleton.2 rfl
  | cons x w ih =>
    intro h
    refine List.mem_flatMap.2 ⟨_, ih (noUndo_tail h), ?_⟩
    refine List.mem_map.2 ⟨x, List.mem_filter.2 ⟨List.mem_finRange x, ?_⟩, rfl⟩
    cases w with
    | nil => simp
    | cons y w => simpa using fun e => h.1 e.symm

theorem same_of_nodup {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ra | ra <;> rcases List.mem_cons.1 hb with rb | rb
    · rw [ra, rb]
    · exact absurd (List.mem_map.2 ⟨b, rb, by rw [← e, ra]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, ra, by rw [e, rb]⟩) h.1
    · exact ih h.2 ra rb

/-- Whether recipes of `i` flips can be told apart by where they put the points `P` and `Q`. -/
def Clear {k : Nat} (m : Fin k → Turn Rat) (P Q : Point Rat) (i : Nat) : Prop :=
  ∀ u v : List (Fin k), NoUndo u → NoUndo v → u.length = i → v.length = i →
    go m u P = go m v P → go m u Q = go m v Q → u = v

theorem go_append {k : Nat} (m : Fin k → Turn Rat) (u v : List (Fin k)) (X : Point Rat) :
    go m (u ++ v) X = go m u (go m v X) := by simp [go]

theorem go_reverse {k : Nat} (m : Fin k → Turn Rat) (inv : ∀ s X, (m s).on ((m s).on X) = X)
    (u : List (Fin k)) : ∀ X, go m u.reverse (go m u X) = X := by
  induction u with
  | nil => intro X; rfl
  | cons s u ih =>
    intro X
    rw [List.reverse_cons, go_append]
    show go m u.reverse ((m s).on ((m s).on (go m u X))) = X
    rw [inv, ih]

/-- Twice the area of a triangle, with a sign for the way round. -/
def area (P Q X : Point Rat) : Rat := (Q.1 - P.1) * (X.2 - P.2) - (Q.2 - P.2) * (X.1 - P.1)

theorem area_turn (g : Turn Rat) (P Q X : Point Rat) : area (g.on P) (g.on Q) (g.on X) = - area P Q X := by
  obtain ⟨c, s, a, b, h⟩ := g
  simp only [area, Turn.on]; grind

theorem area_go {k : Nat} (m : Fin k → Turn Rat) (P Q X : Point Rat) (w : List (Fin k)) :
    area (go m w P) (go m w Q) (go m w X) = if w.length % 2 = 0 then area P Q X else - area P Q X := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    show area ((m s).on (go m w P)) ((m s).on (go m w Q)) ((m s).on (go m w X)) = _
    rw [area_turn, ih, List.length_cons]
    split <;> split <;> first | omega | simp [Rat.neg_neg]

/-- The count: if recipes of up to `n` flips all lead to different places, then no recipe of fewer
than `2 n + 2` flips leads home. -/
theorem none_home {k : Nat} (m : Fin k → Turn Rat) (inv : ∀ s X, (m s).on ((m s).on X) = X)
    (P Q X : Point Rat) (flat : area P Q X ≠ 0) (n : Nat) (c : ∀ i, i ≤ n → Clear m P Q i)
    (w : List (Fin k)) (h : NoUndo w) (h0 : w ≠ []) (hl : w.length < 2 * n + 2)
    (hP : go m w P = P) (hQ : go m w Q = Q) (hX : go m w X = X) : False := by
  have ar := area_go m P Q X w
  rw [hP, hQ, hX] at ar
  by_cases ev : w.length % 2 = 0
  · let i := w.length / 2
    have split : w.take i ++ w.drop i = w := List.take_append_drop i w
    have nu := noUndo_append (w.take i) (w.drop i) (by rw [split]; exact h)
    have pos : 0 < w.length := List.length_pos_iff.2 h0
    have l1 : (w.take i).length = i := by rw [List.length_take]; omega
    have l2 : (w.drop i).length = i := by rw [List.length_drop]; omega
    have move : ∀ Y, go m w Y = Y → go m (w.drop i) Y = go m (w.take i).reverse Y := by
      intro Y hY
      rw [← split, go_append] at hY
      have := go_reverse m inv (w.take i) (go m (w.drop i) Y)
      rw [hY] at this
      exact this.symm
    have same := c i (by omega) (w.drop i) (w.take i).reverse nu.2 (noUndo_reverse _ nu.1) l2
      (by rw [List.length_reverse, l1]) (move P hP) (move Q hQ)
    -- the middle two flips would be the same
    have bad : ∀ u : List (Fin k), u ≠ [] → ¬ NoUndo (u ++ u.reverse) := by
      intro u
      induction u with
      | nil => intro e; exact absurd rfl e
      | cons a u ih =>
        intro _ hn
        cases u with
        | nil => exact hn.1 rfl
        | cons b u =>
          refine ih (by simp) ?_
          have := noUndo_tail (x := a) (by simpa using hn : NoUndo (a :: ((b :: u) ++ (b :: u).reverse ++ [a])))
          exact (noUndo_append _ _ this).1
    refine bad (w.take i) (fun e => ?_) (by rw [← same, split]; exact h)
    rw [e] at l1; simp at l1; omega
  · rw [ite_eq_right ev] at ar
    exact flat (by grind)

end Flips
