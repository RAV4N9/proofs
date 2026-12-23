/-
A deck is the list of the colours of its cards, top card first. Colours are numbers.
-/

/-- Put a card of colour c under the first card of this pile, or on the empty pile. -/
def tuck (c : Nat) : List Nat → List Nat
  | [] => [c]
  | y :: r => y :: c :: r

/-- Put a further card of colour c into the deck: below the bottom-most card of colour c,
with one other card between them if there is one. -/
def below (c : Nat) : List Nat → List Nat
  | [] => []
  | x :: r => if c ∈ r then x :: below c r else x :: tuck c r

/-- One move: a card with the colour of the top card goes in below the bottom-most card of
that colour, one other card between them, and the top card is taken away. -/
def move : List Nat → List Nat
  | [] => []
  | c :: r => (below c (c :: r)).tail

/-- The deck after t moves. -/
def run : Nat → List Nat → List Nat
  | 0, d => d
  | t + 1, d => move (run t d)

/-- The deck d lies on a loop of exactly T moves: it is back after T moves, and not before. -/
def LoopLength (d : List Nat) (T : Nat) : Prop :=
  0 < T ∧ run T d = d ∧ ∀ s, 0 < s → s < T → run s d ≠ d
