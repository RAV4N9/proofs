/-!
# A solid that rolls over paper

Three solids are tipped over their edges, again and again, on paper with a grid.
The pyramid (four corners, four equal triangles) and the sealed envelope (four corners, two sides)
always set the same corner down on the same point of the grid, whatever way they came.
The cube does not.

The corners of the pyramid and of the envelope are named by two bits: `(false, false)`, `(true, false)`,
`(false, true)` and `(true, true)`. A point of the grid is `(x, y)`: `x` steps along the first direction
of the grid and `y` along the second.
-/

/-- Is this number odd? -/
def odd (n : Int) : Bool := n % 2 == 1

/-- The corner that belongs on the grid point `(x, y)`. It depends only on whether `x` and `y` are odd. -/
abbrev Corner := Bool × Bool
def belongs (x y : Int) : Corner := (odd x, odd y)

theorem odd_succ (n : Int) : odd (n + 1) = !odd n := by
  unfold odd; rcases Int.emod_two_eq n with h | h <;> simp [Int.add_emod, h]

theorem odd_pred (n : Int) : odd (n - 1) = !odd n := by
  have := odd_succ (n - 1); simp at this; simp [this]

/-! ## The pyramid -/

/-- The pyramid stands on a triangle of the paper. With `up = true` that is the triangle with corners
`(x, y)`, `(x+1, y)`, `(x, y+1)`; with `up = false` the one with corners `(x+1, y+1)`, `(x, y+1)`, `(x+1, y)`.
`a`, `b`, `c` are the corners of the pyramid that stand there, in this order, and `top` is the one in the air. -/
structure Pyramid where
  (x y : Int) (up : Bool) (a b c top : Corner)

/-- The three points of the paper under the pyramid. -/
def Pyramid.points (p : Pyramid) : (Int × Int) × (Int × Int) × (Int × Int) :=
  if p.up then ((p.x, p.y), (p.x + 1, p.y), (p.x, p.y + 1))
  else ((p.x + 1, p.y + 1), (p.x, p.y + 1), (p.x + 1, p.y))

/-- The edge to tip over, named by the corner on the ground that is not on it. That corner goes up,
the top comes down on the other side of the edge, and the two corners on the edge stay where they are. -/
inductive Edge | awayFromA | awayFromB | awayFromC

def Pyramid.tip (p : Pyramid) : Edge → Pyramid
  | .awayFromA => { p with up := !p.up, a := p.top, b := p.c, c := p.b, top := p.a }
  | .awayFromB => { p with x := if p.up then p.x - 1 else p.x + 1, up := !p.up, a := p.c, b := p.top, c := p.a, top := p.b }
  | .awayFromC => { p with y := if p.up then p.y - 1 else p.y + 1, up := !p.up, a := p.b, b := p.a, c := p.top, top := p.c }

/-- The two corners on the edge stay on their points: this is what makes `tip` a tip over that edge. -/
theorem Pyramid.tip_keeps_edge (p : Pyramid) :
    ((p.tip .awayFromA).points.2.1 = p.points.2.2 ∧ (p.tip .awayFromA).b = p.c ∧
     (p.tip .awayFromA).points.2.2 = p.points.2.1 ∧ (p.tip .awayFromA).c = p.b) ∧
    ((p.tip .awayFromB).points.1 = p.points.2.2 ∧ (p.tip .awayFromB).a = p.c ∧
     (p.tip .awayFromB).points.2.2 = p.points.1 ∧ (p.tip .awayFromB).c = p.a) ∧
    ((p.tip .awayFromC).points.1 = p.points.2.1 ∧ (p.tip .awayFromC).a = p.b ∧
     (p.tip .awayFromC).points.2.1 = p.points.1 ∧ (p.tip .awayFromC).b = p.a) := by
  rcases p with ⟨x, y, up, a, b, c, top⟩
  cases up <;> simp [tip, points]

/-- At the start the pyramid stands at `(0, 0)`, `(1, 0)`, `(0, 1)`, every corner where it belongs. -/
def Pyramid.start : Pyramid := ⟨0, 0, true, (false, false), (true, false), (false, true), (true, true)⟩

/-- Every corner on the ground stands on a point where it belongs. -/
def Pyramid.Fits (p : Pyramid) : Prop :=
  p.a = belongs p.points.1.1 p.points.1.2 ∧
  p.b = belongs p.points.2.1.1 p.points.2.1.2 ∧
  p.c = belongs p.points.2.2.1 p.points.2.2.2

/-- **The pyramid never contradicts itself.** However it is tipped, and however often, every corner
that touches the paper stands on a point where it belongs. -/
theorem pyramid_fits (way : List Edge) : (way.foldl Pyramid.tip Pyramid.start).Fits := by
  suffices h : ∀ p : Pyramid, (p.Fits ∧ p.top = if p.up then belongs (p.x + 1) (p.y + 1) else belongs p.x p.y) →
      (way.foldl Pyramid.tip p).Fits from
    h _ ⟨⟨by decide, by decide, by decide⟩, by decide⟩
  induction way with
  | nil => intro p h; exact h.1
  | cons e way ih =>
    intro p h
    apply ih
    rcases p with ⟨x, y, up, a, b, c, top⟩
    cases up <;> cases e <;>
      simp_all [Pyramid.Fits, Pyramid.points, Pyramid.tip, belongs, odd_succ, odd_pred]

/-- So two ways to the same triangle end with the same corners on the same points. -/
theorem pyramid_same_print (v w : List Edge)
    (hx : (v.foldl Pyramid.tip Pyramid.start).x = (w.foldl Pyramid.tip Pyramid.start).x)
    (hy : (v.foldl Pyramid.tip Pyramid.start).y = (w.foldl Pyramid.tip Pyramid.start).y)
    (hu : (v.foldl Pyramid.tip Pyramid.start).up = (w.foldl Pyramid.tip Pyramid.start).up) :
    (v.foldl Pyramid.tip Pyramid.start).a = (w.foldl Pyramid.tip Pyramid.start).a ∧
    (v.foldl Pyramid.tip Pyramid.start).b = (w.foldl Pyramid.tip Pyramid.start).b ∧
    (v.foldl Pyramid.tip Pyramid.start).c = (w.foldl Pyramid.tip Pyramid.start).c := by
  have hv := pyramid_fits v
  have hw := pyramid_fits w
  simp only [Pyramid.Fits, Pyramid.points, hx, hy, hu] at hv hw
  exact ⟨hv.1.trans hw.1.symm, hv.2.1.trans hw.2.1.symm, hv.2.2.trans hw.2.2.symm⟩

/-! ## The sealed envelope -/

/-- The envelope lies on the rectangle with corners `(x, y)`, `(x+1, y)`, `(x+1, y+1)`, `(x, y+1)`, and
`a`, `b`, `c`, `d` are its corners there, in this order. `front` says which side is on the paper. -/
structure Envelope where
  (x y : Int) (front : Bool) (a b c d : Corner)

inductive Side | right | left | far | near

/-- Turn it over an edge, like a page: the corners on the edge stay, the other two swing across. -/
def Envelope.turn (p : Envelope) : Side → Envelope
  | .right => ⟨p.x + 1, p.y, !p.front, p.b, p.a, p.d, p.c⟩
  | .left => ⟨p.x - 1, p.y, !p.front, p.b, p.a, p.d, p.c⟩
  | .far => ⟨p.x, p.y + 1, !p.front, p.d, p.c, p.b, p.a⟩
  | .near => ⟨p.x, p.y - 1, !p.front, p.d, p.c, p.b, p.a⟩

def Envelope.start : Envelope := ⟨0, 0, true, (false, false), (true, false), (true, true), (false, true)⟩

/-- **The envelope never contradicts itself**: its corners stand where they belong, and which side
is down depends only on the place. -/
theorem envelope_fits (way : List Side) :
    let p := way.foldl Envelope.turn Envelope.start
    p.a = belongs p.x p.y ∧ p.b = belongs (p.x + 1) p.y ∧ p.c = belongs (p.x + 1) (p.y + 1) ∧
    p.d = belongs p.x (p.y + 1) ∧ p.front = (odd p.x == odd p.y) := by
  suffices h : ∀ p : Envelope,
      (p.a = belongs p.x p.y ∧ p.b = belongs (p.x + 1) p.y ∧ p.c = belongs (p.x + 1) (p.y + 1) ∧
        p.d = belongs p.x (p.y + 1) ∧ p.front = (odd p.x == odd p.y)) →
      let p := way.foldl Envelope.turn p
      p.a = belongs p.x p.y ∧ p.b = belongs (p.x + 1) p.y ∧ p.c = belongs (p.x + 1) (p.y + 1) ∧
      p.d = belongs p.x (p.y + 1) ∧ p.front = (odd p.x == odd p.y) from
    h _ (by decide)
  induction way with
  | nil => intro p h; exact h
  | cons e way ih =>
    intro p h
    apply ih
    rcases p with ⟨x, y, front, a, b, c, d⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    cases e <;> simp [Envelope.turn, belongs, odd_succ, odd_pred] <;>
      cases odd x <;> cases odd y <;> rfl

/-! ## The cube, for contrast -/

/-- A cube on squared paper, seen as a die: the numbers of the faces on top, to the north and to the east.
The face opposite to `n` is `7 - n`. -/
structure Cube where
  (x y : Int) (top north east : Nat)
  deriving DecidableEq

def Cube.roll (p : Cube) : Side → Cube
  | .right => { p with x := p.x + 1, top := 7 - p.east, east := p.top }
  | .left => { p with x := p.x - 1, top := p.east, east := 7 - p.top }
  | .far => { p with y := p.y + 1, top := 7 - p.north, north := p.top }
  | .near => { p with y := p.y - 1, top := p.north, north := 7 - p.top }

/-- **The cube contradicts itself.** Roll it once around a point of the paper: right, far, left, near.
It is back on its first square, but the 1 is no longer on top: the corner of the cube that stands on
that point has made a third of a turn. -/
theorem cube_comes_back_turned :
    [Side.right, .far, .left, .near].foldl Cube.roll ⟨0, 0, 1, 2, 3⟩ = ⟨0, 0, 4, 6, 2⟩ := by decide

#print axioms pyramid_fits
#print axioms Pyramid.tip_keeps_edge
#print axioms pyramid_same_print
#print axioms envelope_fits
#print axioms cube_comes_back_turned
