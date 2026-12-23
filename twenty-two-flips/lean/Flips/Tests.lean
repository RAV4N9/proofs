import Flips.Statements
/- Small checks that the definitions mean what they should. -/
namespace Flips
-- the triangle really has sides 13, 14 and 15
#guard dist2 (triangle 0) (triangle 1) == 14 * 14
#guard dist2 (triangle 1) (triangle 2) == 15 * 15
#guard dist2 (triangle 2) (triangle 0) == 13 * 13
-- a flip over the bottom side turns the top corner upside down and leaves the other two alone
#guard flip triangle (side3 0) 2 == (5, -12)
#guard flip triangle (side3 0) 0 == (0, 0)
#guard flip triangle (side3 0) 1 == (14, 0)
-- the second flip is over the side where it lies now, not where it lay at the start
#guard flip (flip triangle (side3 0)) (side3 1) 0 == (448/25, -336/25)
#guard flip (flip triangle (side3 0)) (side3 1) 2 == (5, -12)
-- twice over the same side changes nothing
#guard flip (flip triangle (side3 1)) (side3 1) 0 == (0, 0)
-- what counts as undoing
example : ¬ NoUndo [1, 2, 2, 3] := by simp [NoUndo]
example : NoUndo [1, 2, 1, 3] := by simp [NoUndo]
end Flips
