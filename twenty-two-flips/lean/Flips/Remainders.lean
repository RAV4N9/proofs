import Flips.Shorter
/- Telling places apart by whole-number remainders, because that is quick to check: each place with
fractions as coordinates gets a pair of remainders on division by a fixed number `p`. Places with
different remainders are different. -/
namespace Flips
open Lean.Grind

def p : Nat := 2305843009213693951

/-- A mirror in whole numbers: `C/d`, `S/d`, `x/d`, `y/d` are its four numbers, and `c s n a b` are the
remainders that stand for `C/d`, `S/d`, `-C/d`, `x/d`, `y/d`; `e` stands for `1/d`. -/
structure Whole where
  C : Int
  S : Int
  x : Int
  y : Int
  d : Int
  e : Int
  c : Nat
  s : Nat
  n : Nat
  a : Nat
  b : Nat

def Whole.fits (w : Whole) (g : Turn Rat) : Prop :=
  (g.c * w.d = w.C ∧ g.s * w.d = w.S ∧ g.x * w.d = w.x ∧ g.y * w.d = w.y) ∧
  (p : Int) ∣ w.d * w.e - 1 ∧ (p : Int) ∣ w.d * w.c - w.C ∧ (p : Int) ∣ w.d * w.s - w.S ∧
  (p : Int) ∣ w.d * w.n + w.C ∧ (p : Int) ∣ w.d * w.a - w.x ∧ (p : Int) ∣ w.d * w.b - w.y

instance (w : Whole) (g : Turn Rat) : Decidable (w.fits g) := by unfold Whole.fits; infer_instance

def Whole.move (w : Whole) (q : Nat × Nat) : Nat × Nat :=
  ((w.c * q.1 + w.s * q.2 + w.a) % p, (w.s * q.1 + w.n * q.2 + w.b) % p)

/-- The pair of remainders `r` stands for the place `q`. -/
def Stands (q : Point Rat) (r : Nat × Nat) : Prop :=
  ∃ D E X Y : Int, q.1 * D = X ∧ q.2 * D = Y ∧ (p : Int) ∣ D * E - 1 ∧
    (p : Int) ∣ r.1 * D - X ∧ (p : Int) ∣ r.2 * D - Y

/- Four pieces of plain algebra in whole numbers. -/
theorem alg_one {d e D E P k j : Int} (h1 : d * e - 1 = P * k) (h2 : D * E - 1 = P * j) :
    d * D * (e * E) - 1 = P * (k * (D * E) + j) := by
  have : d * D * (e * E) - 1 - P * (k * (D * E) + j)
      = (d * e - 1 - P * k) * (D * E) + (D * E - 1 - P * j) := by clear h1 h2; grind
  rw [h1, h2] at this; simp at this; omega

theorem alg_move {d D C S x X Y c s a r1 r2 z z' P k1 k2 k4 j1 j2 : Int}
    (f1 : d * c - C = P * k1) (f2 : d * s - S = P * k2) (f3 : d * a - x = P * k4)
    (h1 : r1 * D - X = P * j1) (h2 : r2 * D - Y = P * j2) (t : z' + P * z = c * r1 + s * r2 + a) :
    z' * (d * D) - (C * X + S * Y + x * D)
      = P * (C * j1 + S * j2 + D * (k1 * r1 + k2 * r2 + k4) - d * D * z) := by
  have : z' * (d * D) - (C * X + S * Y + x * D) - P * (C * j1 + S * j2 + D * (k1 * r1 + k2 * r2 + k4) - d * D * z)
      = (z' + P * z - (c * r1 + s * r2 + a)) * (d * D) + (d * c - C - P * k1) * (r1 * D)
        + (d * s - S - P * k2) * (r2 * D) + (d * a - x - P * k4) * D
        + (r1 * D - X - P * j1) * C + (r2 * D - Y - P * j2) * S := by
    clear f1 f2 f3 h1 h2 t; grind
  rw [f1, f2, f3, h1, h2, t] at this; simp at this; omega

theorem alg_same {r r' D D' E E' X X' P j j' i i' : Int} (hj : D * E - 1 = P * j) (hj' : D' * E' - 1 = P * j')
    (h : r * D - X = P * i) (h' : r' * D' - X' = P * i') (x : X * D' = X' * D) :
    r - r' = P * ((i * D' - i' * D) * (E * E') - (r - r') * (j * (D' * E') + j')) := by
  have : r - r' - P * ((i * D' - i' * D) * (E * E') - (r - r') * (j * (D' * E') + j'))
      = ((r * D - X - P * i) * D' - (r' * D' - X' - P * i') * D + (X * D' - X' * D)) * (E * E')
        - (r - r') * ((D * E - 1 - P * j) * (D' * E') + (D' * E' - 1 - P * j')) := by
    clear hj hj' h h' x; grind
  rw [hj, hj', h, h', x] at this; simp at this; omega

theorem stands_move (w : Whole) (g : Turn Rat) (f : w.fits g) (q : Point Rat) (r : Nat × Nat)
    (h : Stands q r) : Stands (g.on q) (w.move r) := by
  obtain ⟨⟨f1, f2, f3, f4⟩, ⟨k0, f5⟩, ⟨k1, f6⟩, ⟨k2, f7⟩, ⟨k3, f8⟩, ⟨k4, f9⟩, ⟨k5, f10⟩⟩ := f
  obtain ⟨D, E, X, Y, h1, h2, ⟨j0, h3⟩, ⟨j1, h4⟩, ⟨j2, h5⟩⟩ := h
  refine ⟨w.d * D, w.e * E, w.C * X + w.S * Y + w.x * D, w.S * X - w.C * Y + w.y * D, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Turn.on, Rat.intCast_add, Rat.intCast_mul, ← h1, ← h2, ← f1, ← f2, ← f3]; grind
  · simp only [Turn.on, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub, ← h1, ← h2, ← f1, ← f2, ← f4]; grind
  · exact ⟨_, alg_one f5 h3⟩
  · have t := Int.emod_add_mul_ediv ((w.c : Int) * r.1 + w.s * r.2 + w.a) p
    have := alg_move f6 f7 f9 h4 h5 t
    exact ⟨_, by simpa only [Whole.move, Int.natCast_emod, Int.natCast_add, Int.natCast_mul] using this⟩
  · have t := Int.emod_add_mul_ediv ((w.s : Int) * r.1 + w.n * r.2 + w.b) p
    have f8' : w.d * w.n - (-w.C) = p * k3 := by rw [← f8]; omega
    have := alg_move f7 f8' f10 h4 h5 t
    rw [Int.neg_mul, ← Int.sub_eq_add_neg] at this
    exact ⟨_, by simpa only [Whole.move, Int.natCast_emod, Int.natCast_add, Int.natCast_mul] using this⟩

theorem move_small (w : Whole) (r : Nat × Nat) : (w.move r).1 < p ∧ (w.move r).2 < p :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem eq_of_dvd (a b : Nat) (ha : a < p) (hb : b < p) (h : (p : Int) ∣ (a : Int) - b) : a = b := by
  unfold p at *; omega

/-- Pairs that stand for the same place are the same pair. -/
theorem stands_same (q : Point Rat) (r r' : Nat × Nat) (h : Stands q r) (h' : Stands q r')
    (l : r.1 < p ∧ r.2 < p) (l' : r'.1 < p ∧ r'.2 < p) : r = r' := by
  obtain ⟨D, E, X, Y, h1, h2, ⟨j0, h3⟩, ⟨j1, h4⟩, ⟨j2, h5⟩⟩ := h
  obtain ⟨D', E', X', Y', h1', h2', ⟨j0', h3'⟩, ⟨j1', h4'⟩, ⟨j2', h5'⟩⟩ := h'
  have x : X * D' = X' * D := by
    have : (X : Rat) * D' = X' * D := by rw [← h1, ← h1']; grind
    exact_mod_cast this
  have y : Y * D' = Y' * D := by
    have : (Y : Rat) * D' = Y' * D := by rw [← h2, ← h2']; grind
    exact_mod_cast this
  have e1 : r.1 = r'.1 := eq_of_dvd _ _ l.1 l'.1 ⟨_, alg_same h3 h3' h4 h4' x⟩
  have e2 : r.2 = r'.2 := eq_of_dvd _ _ l.2 l'.2 ⟨_, alg_same h3 h3' h5 h5' y⟩
  exact Prod.ext e1 e2

/-- One entry of the count: which side was used last (0 for none) and the remainders of two places. -/
structure Entry where
  id : Nat
  P : Nat × Nat
  Q : Nat × Nat

def Entry.code (e : Entry) : Nat := (e.P.1 + p * (e.P.2 + p * (e.Q.1 + p * e.Q.2))) % 2305843009213693907

def make (i : Nat) (w : Whole) (P Q : Nat × Nat) : Entry :=
  first ((w.c * P.1 + w.s * P.2 + w.a) % p) fun a => first ((w.s * P.1 + w.n * P.2 + w.b) % p) fun b =>
  first ((w.c * Q.1 + w.s * Q.2 + w.a) % p) fun c => first ((w.s * Q.1 + w.n * Q.2 + w.b) % p) fun d =>
  ⟨i, (a, b), (c, d)⟩

theorem make_eq (i : Nat) (w : Whole) (P Q : Nat × Nat) : make i w P Q = ⟨i, w.move P, w.move Q⟩ := by
  simp only [make, first_eq, Whole.move]

/-- Work out the codes of a list one by one and hand them on. -/
def codes : List Entry → (List Nat → Bool) → Bool
  | [], f => f []
  | e :: l, f => first e.code fun c => codes l fun r => f (c :: r)

theorem codes_eq (l : List Entry) : ∀ f, codes l f = f (l.map Entry.code) := by
  induction l with
  | nil => intro f; rfl
  | cons e l ih => intro f; simp only [codes, first_eq, ih, List.map_cons]

def next (L : List (Nat × Whole)) (l : List Entry) : List Entry :=
  l.flatMap fun e => (L.filter (fun r => !(Nat.beq e.id r.1))).map fun r => make r.1 r.2 e.P e.Q

/-- All recipes of up to `n` more flips land apart. -/
def check (L : List (Nat × Whole)) : Nat → List Entry → Bool
  | 0, l => codes l (apart 61)
  | n + 1, l => codes l (apart 61) && check L n (next L l)

variable {k : Nat} (W : Fin k → Whole)

def listed : List (Nat × Whole) := (List.finRange k).map fun i => (i.val + 1, W i)

def entry (P Q : Nat × Nat) (w : List (Fin k)) : Entry :=
  ⟨match w with | [] => 0 | x :: _ => x.val + 1, w.foldr (fun s r => (W s).move r) P, w.foldr (fun s r => (W s).move r) Q⟩

theorem next_words (P Q : Nat × Nat) (n : Nat) :
    next (listed W) ((words k n).map (entry W P Q)) = (words k (n + 1)).map (entry W P Q) := by
  simp only [next, make_eq, words, List.flatMap_map, List.map_flatMap, listed, List.filter_map, List.map_map]
  congr 1
  funext w
  have : (List.finRange k).filter ((fun r => !(Nat.beq (entry W P Q w).id r.1)) ∘ fun i => (i.val + 1, W i))
      = (List.finRange k).filter (fun y => w.head? != some y) := by
    congr 1
    funext y
    cases w with
    | nil => rfl
    | cons x w =>
      show (!((x.val + 1) == (y.val + 1))) = !(some x == some y)
      congr 1
  rw [this]
  rfl

theorem check_apart (P Q : Nat × Nat) : ∀ n j, check (listed W) n ((words k j).map (entry W P Q)) = true →
    ∀ i, i ≤ n → apart 61 (((words k (j + i)).map (entry W P Q)).map Entry.code) = true := by
  intro n
  induction n with
  | zero => intro j h i hi; obtain rfl : i = 0 := by omega
            simp only [check, codes_eq] at h; exact h
  | succ n ih =>
    intro j h i hi
    simp only [check, codes_eq, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have := ih (j + 1) (by rw [← next_words]; exact h.2) i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

theorem stands_go (m : Fin k → Turn Rat) (f : ∀ s, (W s).fits (m s)) (q : Point Rat) (r : Nat × Nat)
    (h : Stands q r) (w : List (Fin k)) : Stands (go m w q) (w.foldr (fun s r => (W s).move r) r) := by
  induction w with
  | nil => exact h
  | cons s w ih => exact stands_move _ _ (f s) _ _ ih

theorem small_go (r : Nat × Nat) (h : r.1 < p ∧ r.2 < p) (w : List (Fin k)) :
    (w.foldr (fun s r => (W s).move r) r).1 < p ∧ (w.foldr (fun s r => (W s).move r) r).2 < p := by
  cases w with
  | nil => exact h
  | cons s w => exact move_small _ _

/-- If the count finds all remainders apart, the places themselves are apart. -/
theorem clear_of_check (m : Fin k → Turn Rat) (f : ∀ s, (W s).fits (m s)) (P Q : Point Rat) (P' Q' : Nat × Nat)
    (hP : Stands P P') (hQ : Stands Q Q') (sP : P'.1 < p ∧ P'.2 < p) (sQ : Q'.1 < p ∧ Q'.2 < p) (n : Nat)
    (c : check (listed W) n [⟨0, P', Q'⟩] = true) (i : Nat) (hi : i ≤ n) : Clear m P Q i := by
  intro u v hu hv lu lv eP eQ
  have a := check_apart W P' Q' n 0 c i hi
  rw [Nat.zero_add, List.map_map] at a
  have mu := mem_words u hu
  have mv := mem_words v hv
  rw [lu] at mu
  rw [lv] at mv
  refine same_of_nodup _ _ (apart_nodup _ _ a) mu mv ?_
  have h1 := stands_same _ _ _ (stands_go W m f P P' hP u) (by rw [eP]; exact stands_go W m f P P' hP v)
    (small_go W _ sP u) (small_go W _ sP v)
  have h2 := stands_same _ _ _ (stands_go W m f Q Q' hQ u) (by rw [eQ]; exact stands_go W m f Q Q' hQ v)
    (small_go W _ sQ u) (small_go W _ sQ v)
  simp only [Function.comp, Entry.code, entry, h1, h2]

end Flips
