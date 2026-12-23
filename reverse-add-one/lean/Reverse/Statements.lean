import Reverse.Proof
import Reverse.OnlyThen
/-!
# Reverse the digits, add 1: the theorems

All statements are about the definitions in `Reverse/Defs.lean`. The proofs are in `Reverse/Proof.lean`
and, for "only then", in `Reverse/OnlyThen.lean`.
-/
namespace ReverseAddOne

/-- Three decimal digits: "write it backwards, add 1" (999 is followed by 000) visits all 1000 numbers. -/
theorem three_digits : SingleCycle 1000 (fun x => (rev 10 3 x + 1) % 1000) :=
  reverse_add_one_visits_everything 10 (by decide) (by decide) 1

/-- The same for any odd number `n` of digits in any even base `b`. -/
theorem odd_length_even_base (b n : Nat) (hb : 0 < b) (he : b % 2 = 0) (hn : n % 2 = 1) :
    SingleCycle (b ^ n) (fun x => (rev b n x + 1) % b ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  exact reverse_add_one_visits_everything b hb he k

/-- The same for mixed radices that read the same from both ends, when the middle radix `b0` is even. -/
theorem mixed_radices (b0 : Nat) (h0 : 0 < b0) (he : b0 % 2 = 0) (bs : List Nat) (hbs : ∀ B ∈ bs, 0 < B) :
    SingleCycle (size b0 bs) (fun x => (mrev b0 bs x + 1) % size b0 bs) :=
  mixed b0 h0 he bs hbs

/-- Only then: with at least one pair of outer digits, one single cycle needs an even middle radix. (Radix 1 for the
middle digit gives the words with an even number of digits.) -/
theorem mixed_radices_iff (b0 : Nat) (h0 : 0 < b0) (bs : List Nat) (hne : bs ≠ []) (hbs : ∀ B ∈ bs, 2 ≤ B) :
    SingleCycle (size b0 bs) (fun x => (mrev b0 bs x + 1) % size b0 bs) ↔ b0 % 2 = 0 := by
  constructor
  · intro h
    refine Classical.byContradiction fun ho => mixed_odd b0 (by omega) bs hne hbs h
  · intro he
    exact mixed b0 h0 he bs fun B hB => Nat.lt_of_lt_of_le (by decide) (hbs B hB)

/-- Only then, in one base: with at least two digits there is one single cycle exactly when the number of digits is
odd and the base is even. -/
theorem single_cycle_iff (b n : Nat) (hb : 2 ≤ b) (hn : 2 ≤ n) :
    SingleCycle (b ^ n) (fun x => (rev b n x + 1) % b ^ n) ↔ n % 2 = 1 ∧ b % 2 = 0 := by
  constructor
  · intro h
    exact Classical.byContradiction fun ho => uniform_odd b n hb hn ho h
  · rintro ⟨h1, h2⟩
    exact odd_length_even_base b n (by omega) h2 h1

/-- With leading zeros dropped, in any base `b ≥ 2`: every start `x ≥ 1` reaches 2, and from 2 the walk runs
`2, 3, ..., b` and then back to 2. -/
theorem zeros_dropped (b : Nat) (hb : 2 ≤ b) :
    (∀ x, 1 ≤ x → ∃ t, iter (revAdd b) t x = 2) ∧
    (∀ j, j + 2 ≤ b → iter (revAdd b) j 2 = j + 2) ∧ iter (revAdd b) (b - 1) 2 = 2 :=
  ⟨fun x hx => dropped_zeros b hb x hx, revAdd_cycle b hb⟩

end ReverseAddOne
