/-!
# Cloths that hang together: the definitions

Every theorem in `Cloth/Statements.lean` rests on the definitions in this file and on nothing else. Core Lean only.
The theorems here say that the lists used for counting are complete and that `HangsTogether` can be computed.
-/

namespace Cloth

/-- A cloth with `m` warps and `n` wefts. Every warp crosses every weft once.
`c i j = true` says that warp `i` lies over weft `j`; `c i j = false` says that it lies under. -/
abbrev Cloth (m n : Nat) := Fin m → Fin n → Bool

/-- The threads of an `m` by `n` cloth. -/
inductive Thread (m n : Nat) where
  | warp (i : Fin m)
  | weft (j : Fin n)

/-- Two threads cross when one is a warp and the other a weft. -/
def Cross {m n : Nat} : Thread m n → Thread m n → Prop
  | .warp _, .weft _ => True
  | .weft _, .warp _ => True
  | _, _ => False

/-- Threads `a` and `b` cross, and `a` is the upper one there. -/
def Over {m n : Nat} (c : Cloth m n) : Thread m n → Thread m n → Prop
  | .warp i, .weft j => c i j = true
  | .weft j, .warp i => c i j = false
  | _, _ => False

/-- The set `S` of threads lies on top of all the other threads, wherever they cross. -/
def LiesOnTop {m n : Nat} (c : Cloth m n) (S : Thread m n → Prop) : Prop :=
  ∀ a b, S a → ¬ S b → Cross a b → Over c a b

/-- A cloth hangs together when no nonempty proper set of threads lies on top of all the others. -/
def HangsTogether {m n : Nat} (c : Cloth m n) : Prop :=
  ¬ ∃ S : Thread m n → Prop, (∃ a, S a) ∧ (∃ b, ¬ S b) ∧ LiesOnTop c S

/-- One can go from `a` to `b` by steps from a thread to one that it lies over. -/
inductive Reaches {m n : Nat} (c : Cloth m n) : Thread m n → Thread m n → Prop
  | refl (a) : Reaches c a a
  | step {a b d} : Reaches c a b → Over c b d → Reaches c a d

/-! ## Counting -/

/-- All functions from `Fin n` to the entries of the list `L`. -/
def allFuns {α : Type} (L : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => i.elim0]
  | n + 1 => L.flatMap fun a => (allFuns L n).map fun f => Fin.cases a f

/-- All `m` by `n` cloths. `mem_allCloths` and `nodup_allCloths` below: each is listed exactly once. -/
def allCloths (m n : Nat) : List (Cloth m n) :=
  allFuns (allFuns [true, false] n) m

theorem mem_allFuns {α : Type} {L : List α} : ∀ {n : Nat} (f : Fin n → α), (∀ i, f i ∈ L) → f ∈ allFuns L n
  | 0, f, _ => by
    simp only [allFuns, List.mem_singleton]
    funext i; exact i.elim0
  | n + 1, f, h => by
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, h 0, fun i => f i.succ, mem_allFuns _ (fun i => h _), ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

theorem nodup_allFuns {α : Type} {L : List α} (hL : L.Nodup) : ∀ n : Nat, (allFuns L n).Nodup
  | 0 => by simp [allFuns]
  | n + 1 => by
    unfold allFuns List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      refine (nodup_allFuns hL n).imp ?_
      intro f g hfg h
      exact hfg (funext fun i => congrFun h i.succ)
    · refine hL.imp ?_
      intro a b hab x hx y hy hxy
      simp only [List.mem_map] at hx hy
      obtain ⟨f, _, rfl⟩ := hx
      obtain ⟨g, _, rfl⟩ := hy
      exact hab (congrFun hxy 0)

theorem mem_allCloths {m n : Nat} (c : Cloth m n) : c ∈ allCloths m n :=
  mem_allFuns c fun i => mem_allFuns (c i) fun j => by cases c i j <;> simp

theorem nodup_allCloths (m n : Nat) : (allCloths m n).Nodup :=
  nodup_allFuns (nodup_allFuns (by simp) n) m

/-- The set of threads made of the warps marked in `A` and the wefts marked in `B`. -/
def threadSet {m n : Nat} (A : Fin m → Bool) (B : Fin n → Bool) : Thread m n → Prop
  | .warp i => A i = true
  | .weft j => B j = true

/-- What `HangsTogether` says, as a finite search over all sets of warps and all sets of wefts. -/
theorem hangsTogether_iff_search {m n : Nat} (c : Cloth m n) :
    HangsTogether c ↔ ∀ A ∈ allFuns [true, false] m, ∀ B ∈ allFuns [true, false] n,
      ¬ (((∃ i, A i = true) ∨ (∃ j, B j = true)) ∧ ((∃ i, A i = false) ∨ (∃ j, B j = false)) ∧
        ∀ i j, (A i = true → B j = false → c i j = true) ∧ (B j = true → A i = false → c i j = false)) := by
  constructor
  · intro h A _ B _ ⟨h1, h2, h3⟩
    refine h ⟨threadSet A B, ?_, ?_, ?_⟩
    · rcases h1 with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact ⟨.warp i, hi⟩
      · exact ⟨.weft j, hj⟩
    · rcases h2 with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact ⟨.warp i, by simp [threadSet, hi]⟩
      · exact ⟨.weft j, by simp [threadSet, hj]⟩
    · intro a b ha hb hab
      cases a <;> cases b <;> simp_all [threadSet, Cross, Over]
  · intro h ⟨S, h1, h2, h3⟩
    have := Classical.propDecidable
    refine h (fun i => decide (S (.warp i))) (mem_allFuns _ fun i => by cases decide (S (.warp i)) <;> simp)
      (fun j => decide (S (.weft j))) (mem_allFuns _ fun j => by cases decide (S (.weft j)) <;> simp) ⟨?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := h1
      cases a with
      | warp i => exact .inl ⟨i, by simpa using ha⟩
      | weft j => exact .inr ⟨j, by simpa using ha⟩
    · obtain ⟨a, ha⟩ := h2
      cases a with
      | warp i => exact .inl ⟨i, by simpa using ha⟩
      | weft j => exact .inr ⟨j, by simpa using ha⟩
    · intro i j
      constructor
      · intro ha hb
        exact h3 (.warp i) (.weft j) (by simpa using ha) (by simpa using hb) trivial
      · intro hb ha
        exact h3 (.weft j) (.warp i) (by simpa using hb) (by simpa using ha) trivial

instance {m n : Nat} (c : Cloth m n) : Decidable (HangsTogether c) :=
  decidable_of_iff _ (hangsTogether_iff_search c).symm

/-- `s m n` is the number of `m` by `n` cloths that hang together. -/
def s (m n : Nat) : Nat :=
  ((allCloths m n).filter fun c => HangsTogether c).length

/-- A prime number: at least 2, with no divisors but 1 and itself. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

instance (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff (2 ≤ p ∧ ∀ d, d < p + 1 → d ∣ p → d = 1 ∨ d = p) (by
    constructor
    · rintro ⟨h2, h⟩
      exact ⟨h2, fun d hd => h d (by have := Nat.le_of_dvd (by omega) hd; omega) hd⟩
    · rintro ⟨h2, h⟩
      exact ⟨h2, fun d _ hd => h d hd⟩)

/-- `D m` is the product of the primes `p` for which `p - 1` divides `m - 1` (meant for `m ≥ 2`,
where all such primes are at most `m`). -/
def D (m : Nat) : Nat :=
  ((List.range (m + 1)).filter fun p => IsPrime p ∧ (p - 1) ∣ (m - 1)).foldr (· * ·) 1

/-! ## The recurrence -/

/-- The binomial coefficients, by Pascal's rule (core Lean has none). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

/-- `f 0 + f 1 + ... + f m`, with both ends. -/
def sumUpTo (m : Nat) (f : Nat → Int) : Int := ((List.range (m + 1)).map f).sum

/-- The numbers `s` with a sign, and with a border: `(-1)^i` for `j = 0`, `(-1)^j` for `i = 0`, and
`- s i j` inside. -/
def signed (i j : Nat) : Int :=
  if j = 0 then (-1) ^ i else if i = 0 then (-1) ^ j else - (s i j : Int)

/-! ## Load-bearing crossings -/

/-- The cloth with the crossing of warp `i` and weft `j` flipped. -/
def flip {m n : Nat} (c : Cloth m n) (i : Fin m) (j : Fin n) : Cloth m n :=
  fun i' j' => if i' = i ∧ j' = j then !(c i' j') else c i' j'

/-- The cloth with this crossing flipped does not hang together. -/
def LoadBearing {m n : Nat} (c : Cloth m n) (i : Fin m) (j : Fin n) : Prop := ¬ HangsTogether (flip c i j)

/-- A closed loop of load-bearing crossings: `k ≥ 3` different threads `v 0, ..., v (k-1)` in a ring, each
meeting the next, and the last the first, at a load-bearing crossing. -/
structure LoadBearingLoop {m n : Nat} (c : Cloth m n) (k : Nat) (v : Nat → Thread m n) : Prop where
  three : 3 ≤ k
  inj : ∀ i j, i < k → j < k → v i = v j → i = j
  step : ∀ t, t < k → ∃ i j, LoadBearing c i j ∧
    ((v t = .warp i ∧ v ((t + 1) % k) = .weft j) ∨ (v t = .weft j ∧ v ((t + 1) % k) = .warp i))

end Cloth
