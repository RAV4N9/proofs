import Reverse.Defs
/-! The longest walk with leading zeros dropped: the definitions. -/
namespace ReverseAddOne

/-- `x` is one of the numbers `2, ..., b` of the cycle. -/
def OnCycle (b x : Nat) : Prop := 2 ≤ x ∧ x ≤ b

/-- The walk from `x` meets the cycle after exactly `t` steps, and not before. -/
def Enters (b x t : Nat) : Prop :=
  OnCycle b (iter (revAdd b) t x) ∧ ∀ s, s < t → ¬ OnCycle b (iter (revAdd b) s x)

/-- The length of the longest walk from a number with `n` digits. -/
def longest (b n : Nat) : Nat := if n % 2 = 0 then (b - 1) * n else (b - 1) * (n - 1) + 1

/-- The least start with that length: `1, 11, 101, 1001, ...` in base `b`. -/
def start (b n : Nat) : Nat := if n = 1 then 1 else b ^ (n - 1) + 1

end ReverseAddOne
