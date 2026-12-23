import Cloth
/-!
Small cases, by running the definitions. No theorem of the project is used here: only definitions, and the proof in
`Cloth/Defs.lean` that `HangsTogether` can be decided by a search. `#guard` stops the build when it fails;
`decide +kernel` is checked by Lean's kernel.
-/

/-! ## Cloths, counted by listing them all -/
namespace Cloth

#guard (allCloths 2 3).length = 2 ^ 6
#guard (allCloths 3 3).length = 2 ^ 9
example : s 2 2 = 2 := by decide +kernel
example : s 2 3 = 6 := by decide +kernel
#guard s 2 2 = 2
#guard s 2 3 = 6
#guard s 3 3 = 102
#guard s 3 4 = 906
#guard [s 1 1, s 1 2, s 1 3, s 2 1, s 3 1] = [0, 0, 0, 0, 0]
#guard s 1 0 = 1 -- one thread alone: this is why the theorems ask for `n ≥ 1`
#guard s 2 2 % 3 ≠ 0 -- `p = 3`, `m = 2`: the condition `p - 1 ∣ m - 1` is needed
#guard (List.range 14).map D = [1, 1, 2, 6, 2, 30, 2, 42, 2, 30, 2, 66, 2, 2730]
-- `s 4 4 = 22730` takes some seconds as a compiled program: `lake exe count 4 4`

/-- A cloth from its rows, `1` for over. -/
def ofRows (m n : Nat) (L : List (List Nat)) : Cloth m n := fun i j => (L[i.val]!)[j.val]! == 1

-- a plain weave, a cloth with a warp on top, two layers
#guard HangsTogether (ofRows 2 2 [[1, 0], [0, 1]])
#guard ¬ HangsTogether (ofRows 2 2 [[1, 1], [0, 1]])
#guard ¬ HangsTogether (ofRows 4 4 [[1, 0, 1, 1], [0, 1, 1, 1], [0, 0, 1, 0], [0, 0, 0, 1]])

/-! ### The recurrence, with the counted numbers put in -/

#guard (List.range 6).map (choose 5) = [1, 5, 10, 10, 5, 1]
#guard sumUpTo 3 (fun i => i * i) = 14
#guard [(2, 2), (2, 3), (3, 3), (1, 3), (0, 4), (3, 0)].all fun (m, n) =>
  sumUpTo m (fun i => sumUpTo n (fun j =>
    (choose m i : Int) * (choose n j : Int) * signed i j * 2 ^ ((m - i) * (n - j)))) == 0

/-! ### Load-bearing crossings -/

instance {m n : Nat} (c : Cloth m n) (i : Fin m) (j : Fin n) : Decidable (LoadBearing c i j) :=
  inferInstanceAs (Decidable (¬ HangsTogether (flip c i j)))

/-- The load-bearing crossings, as pairs of numbers. -/
def bearing {m n : Nat} (c : Cloth m n) : List (Nat × Nat) :=
  (List.finRange m).flatMap fun i => ((List.finRange n).filter fun j => LoadBearing c i j).map fun j => (i.val, j.val)

/-- One round of taking away every crossing that is the only one left on its warp or on its weft. What closes a loop
is never taken away; without a loop nothing is left after enough rounds. -/
def peel (E : List (Nat × Nat)) : List (Nat × Nat) :=
  E.filter fun e => 2 ≤ E.countP (fun f => f.1 == e.1) && 2 ≤ E.countP (fun f => f.2 == e.2)
def hasLoop (E : List (Nat × Nat)) : Bool := !(((List.range E.length).foldl (fun E _ => peel E) E).isEmpty)

#guard hasLoop [(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)]
#guard !hasLoop [(0, 0), (0, 1), (1, 0), (2, 1)]

-- the example that reaches the bound: warp 0 and weft 0 carry the five load-bearing crossings
#guard HangsTogether (ofRows 3 3 [[1, 0, 0], [0, 1, 1], [0, 1, 1]])
#guard bearing (ofRows 3 3 [[1, 0, 0], [0, 1, 1], [0, 1, 1]]) = [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]

/-- The cloths that hang together, each with its load-bearing crossings. -/
def bearings (m n : Nat) : List (List (Nat × Nat)) := ((allCloths m n).filter (HangsTogether ·)).map bearing

-- all 102 cloths with three threads each way: no loop, at most five, and five is reached
#guard (bearings 3 3).length = 102 ∧ (bearings 3 3).all (fun E => !hasLoop E && E.length ≤ 5) ∧
  (bearings 3 3).any (fun E => E.length = 5)
-- two warps: every crossing, so there are loops
#guard (bearings 2 3).all (fun E => E.length = 6 && hasLoop E)

end Cloth
