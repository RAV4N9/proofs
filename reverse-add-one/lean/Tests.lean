import Reverse
/-!
Small cases, by running the definitions. No theorem of the project is used here: only definitions. `#guard` stops the build when it fails;
`decide +kernel` is checked by Lean's kernel.
-/

/-! ## Reverse the digits, add 1 -/
namespace ReverseAddOne

/-- The walk on `n` digits in base `b`. -/
def walk (b n x : Nat) : Nat := (rev b n x + 1) % b ^ n

/-- How many loops `f` makes on `0, ..., N-1`, for `f` one to one: follow each number not yet seen until it was seen. -/
def loops (N : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut seen := Array.replicate N false
  let mut count := 0
  for x in [0:N] do
    if !seen[x]! then
      count := count + 1
      let mut y := x
      for _ in [0:N] do
        if seen[y]! then break
        seen := seen.set! y true
        y := f y
  return count

#guard rev 10 3 120 = 21
#guard (List.range 12).map (fun t => iter (walk 10 3) t 0) = [0, 1, 101, 102, 202, 203, 303, 304, 404, 405, 505, 506]
#guard walk 10 3 999 = 0
#guard loops 1000 (walk 10 3) = 1
#guard loops 100 (walk 10 2) = 6
#guard loops 10000 (walk 10 4) = 51
#guard loops (2 ^ 5) (walk 2 5) = 1 ∧ loops (3 ^ 3) (walk 3 3) = 2

-- mixed radices: 2, 3, 4, 3, 2 with middle radix 4, then with middle radix 5
#guard size 4 [2, 3] = 2 * 3 * 4 * 3 * 2
#guard loops (size 4 [2, 3]) (fun x => (mrev 4 [2, 3] x + 1) % size 4 [2, 3]) = 1
#guard loops (size 5 [2, 3]) (fun x => (mrev 5 [2, 3] x + 1) % size 5 [2, 3]) = 4
-- with equal radices `mrev` is `rev`
#guard (List.range 1000).all fun x => mrev 10 [10] x == rev 10 3 x
#guard (List.range 1024).all fun x => mrev 4 [4, 4] x == rev 4 5 x

-- leading zeros dropped
#guard [revAdd 10 1, revAdd 10 9, revAdd 10 10, revAdd 10 120, revAdd 10 999] = [2, 10, 2, 22, 1000]
#guard (List.range 2000).all fun x => x == 0 || (List.range 40).any fun t => iter (revAdd 10) t x == 2

-- the longest walk: count the steps to the cycle, then compare with `longest` and `start`
/-- The steps from `x` to the cycle, 100 if there are more. -/
def steps (b x : Nat) : Nat := ((List.range 100).find? fun t =>
  let y := iter (revAdd b) t x
  2 ≤ y && y ≤ b).getD 100

/-- Among `1, ..., b ^ n`: the most steps, and the least start that takes them. -/
def most (b n : Nat) : Nat × Nat :=
  (List.range (b ^ n)).foldl (fun p i => let t := steps b (i + 1); if p.1 < t then (t, i + 1) else p) (0, 0)

#guard (List.range 3).all fun i => most 10 (i + 1) == (longest 10 (i + 1), start 10 (i + 1))
#guard (List.range 5).all fun i => most 3 (i + 1) == (longest 3 (i + 1), start 3 (i + 1))
#guard (List.range 8).all fun i => most 2 (i + 1) == (longest 2 (i + 1), start 2 (i + 1))

end ReverseAddOne
