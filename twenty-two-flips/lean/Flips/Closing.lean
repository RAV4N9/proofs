import Flips.Defs
/- Why the two recipes bring every shape home. -/
namespace Flips
open Lean.Grind
variable {I R : Type} [Field R]

/-- A flip with a slide: the general form of a motion that turns the plane over. -/
structure Turn (R : Type) [Field R] where
  c : R
  s : R
  x : R
  y : R
  unit : c * c + s * s = 1

def Turn.on (g : Turn R) (X : Point R) : Point R :=
  (g.c * X.1 + g.s * X.2 + g.x, g.s * X.1 - g.c * X.2 + g.y)

/-- A mirror is such a motion. -/
theorem mirror_turn (P Q : Point R) (h : dist2 P Q ≠ 0) :
    ∃ g : Turn R, ∀ X, mirror P Q X = g.on X := by
  obtain ⟨p, q⟩ := P
  obtain ⟨u, v⟩ := Q
  simp only [dist2] at h
  refine ⟨⟨1 - 2 * (v - q) * (v - q) / dist2 (p, q) (u, v), 2 * (u - p) * (v - q) / dist2 (p, q) (u, v),
    2 * (p * (v - q) - q * (u - p)) * (v - q) / dist2 (p, q) (u, v),
    - 2 * (p * (v - q) - q * (u - p)) * (u - p) / dist2 (p, q) (u, v), ?_⟩, ?_⟩
  · simp only [dist2]; grind
  · intro ⟨x, y⟩
    simp only [mirror, Turn.on, dist2]
    ext <;> grind

/-- A mirror image looked at in a mirror (with a slide) is the mirror image of the picture. -/
theorem mirror_moved (g : Turn R) (P Q X : Point R) :
    mirror (g.on P) (g.on Q) (g.on X) = g.on (mirror P Q X) := by
  obtain ⟨p, q⟩ := P
  obtain ⟨u, v⟩ := Q
  obtain ⟨x, y⟩ := X
  obtain ⟨c, s, a, b, h⟩ := g
  have e : dist2 (Turn.on ⟨c, s, a, b, h⟩ (p, q)) (Turn.on ⟨c, s, a, b, h⟩ (u, v)) = dist2 (p, q) (u, v) := by
    simp only [dist2, Turn.on]; grind
  simp only [mirror, e]
  generalize dist2 (p, q) (u, v) = N
  simp only [Turn.on, Field.div_eq_mul_inv]
  generalize N⁻¹ = n
  ext <;> grind

/-- Twice in the same mirror changes nothing. -/
theorem mirror_twice (P Q X : Point R) (h : dist2 P Q ≠ 0) : mirror P Q (mirror P Q X) = X := by
  obtain ⟨p, q⟩ := P
  obtain ⟨u, v⟩ := Q
  obtain ⟨x, y⟩ := X
  simp only [dist2] at h
  simp only [mirror, dist2]
  ext <;> grind

/-- The motion of the plane that a list of flips amounts to. The mirrors stand still here: they are
the lines through the sides of the shape at the start, and the last one named acts first. -/
def act (T : Shape I R) (w : List (Side I)) (X : Point R) : Point R :=
  w.foldr (fun s Y => mirror (T s.1) (T s.2) Y) X

theorem run_moved (g : Turn R) (w : List (Side I)) :
    ∀ T : Shape I R, run (fun i => g.on (T i)) w = fun i => g.on (run T w i) := by
  induction w with
  | nil => intro T; rfl
  | cons s w ih =>
    intro T
    show run (flip (fun i => g.on (T i)) s) w = _
    have : flip (fun i => g.on (T i)) s = fun i => g.on (flip T s i) := by
      funext i; exact mirror_moved g _ _ _
    rw [this, ih]; rfl

/-- Every named side has two different ends. -/
def Good (T : Shape I R) (w : List (Side I)) : Prop := ∀ s ∈ w, dist2 (T s.1) (T s.2) ≠ 0

theorem run_eq_act (T : Shape I R) (w : List (Side I)) (h : Good T w) :
    run T w = fun i => act T w (T i) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨g, hg⟩ := mirror_turn (T s.1) (T s.2) (h s (by simp))
    have e : flip T s = fun i => g.on (T i) := by funext i; exact hg _
    show run (flip T s) w = _
    rw [e, run_moved, ih (fun t ht => h t (by simp [ht]))]
    funext i
    exact (hg _).symm

/-- Any three mirrors, one after another, are one mirror with a slide. Do that twice and only a
slide is left. -/
theorem six_slide (f g h : Turn R) :
    ∃ t : Point R, ∀ X, f.on (g.on (h.on (f.on (g.on (h.on X))))) = (X.1 + t.1, X.2 + t.2) := by
  have three : ∃ k : Turn R, ∀ X, f.on (g.on (h.on X)) = k.on X := by
    obtain ⟨c, s, a, b, u⟩ := f
    obtain ⟨c', s', a', b', u'⟩ := g
    obtain ⟨c'', s'', a'', b'', u''⟩ := h
    refine ⟨⟨(c * c' + s * s') * c'' + (c * s' - s * c') * s'', (c * c' + s * s') * s'' - (c * s' - s * c') * c'',
      c * (c' * a'' + s' * b'' + a') + s * (s' * a'' - c' * b'' + b') + a,
      s * (c' * a'' + s' * b'' + a') - c * (s' * a'' - c' * b'' + b') + b, ?_⟩, ?_⟩
    · have k1 : (c * c' + s * s') * (c * c' + s * s') + (c * s' - s * c') * (c * s' - s * c') = 1 := by grind
      grind
    · intro X; simp only [Turn.on]; ext <;> grind
  obtain ⟨k, hk⟩ := three
  refine ⟨(k.c * k.x + k.s * k.y + k.x, k.s * k.x - k.c * k.y + k.y), fun X => ?_⟩
  rw [hk, hk]
  obtain ⟨c, s, x, y, u⟩ := k
  simp only [Turn.on]; ext <;> grind

variable (T : Shape I R)

theorem act_six (a b c : Side I) (ha : dist2 (T a.1) (T a.2) ≠ 0) (hb : dist2 (T b.1) (T b.2) ≠ 0)
    (hc : dist2 (T c.1) (T c.2) ≠ 0) :
    ∃ t : Point R, ∀ X, act T [a, b, c, a, b, c] X = (X.1 + t.1, X.2 + t.2) := by
  obtain ⟨f, hf⟩ := mirror_turn _ _ ha
  obtain ⟨g, hg⟩ := mirror_turn _ _ hb
  obtain ⟨h, hh⟩ := mirror_turn _ _ hc
  obtain ⟨t, ht⟩ := six_slide f g h
  exact ⟨t, fun X => by simp only [act, List.foldr, hf, hg, hh, ht]⟩

/-- Two slides, then both undone: nothing has changed. The words may be written with the
mirrors that meet and cancel already left out. -/
theorem slides_cancel {p q p' q' : Point R → Point R}
    (hp : ∃ t : Point R, ∀ X, p X = (X.1 + t.1, X.2 + t.2))
    (hq : ∃ t : Point R, ∀ X, q X = (X.1 + t.1, X.2 + t.2))
    (e : ∀ X, p (p' X) = X) (e' : ∀ X, q (q' X) = X) (X : Point R) : p (q (p' (q' X))) = X := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨u, hu⟩ := hq
  have h1 := e (q' X)
  have h2 := e' X
  rw [ht] at h1
  rw [hu] at h2
  rw [hu, ht]
  have a1 := congrArg Prod.fst h1
  have a2 := congrArg Prod.snd h1
  have b1 := congrArg Prod.fst h2
  have b2 := congrArg Prod.snd h2
  simp only at a1 a2 b1 b2
  ext <;> grind

theorem act_recipe22 (a b c : Side I) (ha : dist2 (T a.1) (T a.2) ≠ 0) (hb : dist2 (T b.1) (T b.2) ≠ 0)
    (hc : dist2 (T c.1) (T c.2) ≠ 0) (X : Point R) : act T (recipe22 a b c) X = X := by
  have ma := fun X => mirror_twice _ _ X ha
  have mb := fun X => mirror_twice _ _ X hb
  have mc := fun X => mirror_twice _ _ X hc
  have key := slides_cancel (p := act T [a, b, c, a, b, c]) (q := act T [b, c, a, b, c, a])
    (p' := act T [c, b, a, c, b, a]) (q' := act T [a, c, b, a, c, b])
    (act_six T a b c ha hb hc) (act_six T b c a hb hc ha)
    (fun X => by simp only [act, List.foldr, ma, mb, mc]) (fun X => by simp only [act, List.foldr, ma, mb, mc]) X
  simp only [act, List.foldr, ma] at key
  simpa only [act, recipe22, List.foldr] using key

theorem act_recipe20 (a b c d : Side I) (ha : dist2 (T a.1) (T a.2) ≠ 0) (hb : dist2 (T b.1) (T b.2) ≠ 0)
    (hc : dist2 (T c.1) (T c.2) ≠ 0) (hd : dist2 (T d.1) (T d.2) ≠ 0) (X : Point R) :
    act T (recipe20 a b c d) X = X := by
  have ma := fun X => mirror_twice _ _ X ha
  have mb := fun X => mirror_twice _ _ X hb
  have mc := fun X => mirror_twice _ _ X hc
  have md := fun X => mirror_twice _ _ X hd
  have key := slides_cancel (p := act T [a, b, c, a, b, c]) (q := act T [d, b, a, d, b, a])
    (p' := act T [c, b, a, c, b, a]) (q' := act T [a, b, d, a, b, d])
    (act_six T a b c ha hb hc) (act_six T d b a hd hb ha)
    (fun X => by simp only [act, List.foldr, ma, mb, mc]) (fun X => by simp only [act, List.foldr, ma, mb, md]) X
  simp only [act, List.foldr, ma, mb] at key
  simpa only [act, recipe20, List.foldr] using key

end Flips
