/-!
# Reverse the digits, add 1: the definitions

Every theorem in `Reverse/Statements.lean` rests on the definitions in this file and on nothing else. Core Lean only.
-/
namespace ReverseAddOne

/-- `f` applied `t` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t+1, x => iter f t (f x)

/-- `f` is one single cycle on `0, ..., N-1`: from any `x` one is back at `x` after `N` steps, and at each `y` at
exactly one time `t < N`. -/
def SingleCycle (N : Nat) (f : Nat → Nat) : Prop :=
  ∀ x, x < N → iter f N x = x ∧
    ∀ y, y < N → ∃ t, (t < N ∧ iter f t x = y) ∧ ∀ s, s < N ∧ iter f s x = y → s = t

/-- The `n` digits of `x` in base `b`, written backwards. Leading zeros count as digits. -/
def rev (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (x % b) * b ^ n + rev b n (x / b)

/-! ### Mixed radices

`b0` is the radix of the middle digit. The list holds the radices of the outer digits, from the outside in; each is
used twice, for the first and for the last digit. The radices of a word are thus `B, B', ..., b0, ..., B', B`. -/

/-- How many words there are. -/
def size (b0 : Nat) : List Nat → Nat
  | [] => b0
  | B :: bs => B * size b0 bs * B

/-- The word written backwards: the last digit `x % B` comes first, the middle word `x / B % M` is written
backwards, and the first digit `x / B / M` comes last. -/
def mrev (b0 : Nat) : List Nat → Nat → Nat
  | [], x => x
  | B :: bs, x => ((x % B) * size b0 bs + mrev b0 bs (x / B % size b0 bs)) * B + x / B / size b0 bs

/-! ### Leading zeros dropped -/

/-- The number of digits of `x` in base `b` (1 for `x < b`). -/
def len (b x : Nat) : Nat := if h : 2 ≤ b ∧ b ≤ x then len b (x / b) + 1 else 1
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- Write `x` backwards, with as many digits as it has, and add 1. -/
def revAdd (b x : Nat) : Nat := rev b (len b x) x + 1

end ReverseAddOne
