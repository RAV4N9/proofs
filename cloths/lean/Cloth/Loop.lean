import Cloth.Defs
/-!
Load-bearing crossings close no loop.
Part 1 (namespace `Loop`): any directed graph in which every arc has enough detours. Part 2: cloths.
-/
namespace Loop

/-! ## Part 1: directed graphs -/

/-- Reachable by a walk of steps `R`. -/
inductive Reach {V : Type} (R : V → V → Prop) : V → V → Prop
  | refl (x) : Reach R x x
  | tail {x y z} : Reach R x y → R y z → Reach R x z

namespace Reach
variable {V : Type} {R Q : V → V → Prop}

theorem trans {x y z : V} (h : Reach R x y) (k : Reach R y z) : Reach R x z := by
  induction k with
  | refl => exact h
  | tail _ s ih => exact ih.tail s

theorem one {x y : V} (h : R x y) : Reach R x y := (refl x).tail h

theorem mono (f : ∀ x y, R x y → Q x y) {x y : V} (h : Reach R x y) : Reach Q x y := by
  induction h with
  | refl => exact refl _
  | tail _ s ih => exact ih.tail (f _ _ s)

theorem symm (f : ∀ x y, R x y → R y x) {x y : V} (h : Reach R x y) : Reach R y x := by
  induction h with
  | refl => exact refl _
  | tail _ s ih => exact (one (f _ _ s)).trans ih

/-- A walk that starts in `P` and ends outside it steps out of `P` somewhere. -/
theorem cross (P : V → Prop) {x y : V} (h : Reach R x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, R u v ∧ P u ∧ ¬ P v := by
  induction h with
  | refl => exact absurd hx hy
  | @tail y z _ s ih =>
    by_cases hp : P y
    · exact ⟨y, z, s, hp, hy⟩
    · exact ih hp

/-- Induction from the front. -/
theorem head_ind {y : V} (M : V → Prop) (h0 : M y) (h1 : ∀ x z, R x z → M z → M x)
    {x : V} (h : Reach R x y) : M x := by
  induction h with
  | refl => exact h0
  | tail _ s ih => exact ih (h1 _ _ s h0)
end Reach

variable {V : Type}

def Strong (A : V → V → Prop) : Prop := ∀ x y, Reach A x y

/-- The graph without the arc `e`. -/
def Del (A : V → V → Prop) (e : V × V) : V → V → Prop := fun x y => A x y ∧ (x, y) ≠ e

/-- `e` is an arc, and without it the graph is no longer strong. -/
def Bears (A : V → V → Prop) (e : V × V) : Prop := A e.1 e.2 ∧ ¬ Strong (Del A e)

/-- Every arc `e` has, whichever other arc `f` is barred, a detour between its ends that ignores directions.
    (For a graph without parallel edges this is 3-edge-connectedness.) -/
def Thick (A : V → V → Prop) : Prop := ∀ e f : V × V, A e.1 e.2 →
  Reach (fun x y => (A x y ∧ (x, y) ≠ e ∧ (x, y) ≠ f) ∨ (A y x ∧ (y, x) ≠ e ∧ (y, x) ≠ f)) e.1 e.2

/-- `f` leans on `e`: every ring (closed walk) through `f` uses `e`, but some ring through `e` avoids `f`. -/
def Leans (A : V → V → Prop) (f e : V × V) : Prop :=
  ¬ Reach (Del A e) f.2 f.1 ∧ Reach (Del A f) e.2 e.1

/-- A walk avoiding `f` either avoids `g` too, or reaches `g` and leaves it again, all without `f`. -/
theorem split {A : V → V → Prop} {f g : V × V} {x y : V} (h : Reach (Del A f) x y) :
    Reach (Del A g) x y ∨ (Reach (Del A f) x g.1 ∧ Reach (Del A f) g.2 y) := by
  induction h with
  | refl => exact .inl (.refl _)
  | @tail y z w s ih =>
    by_cases hg : (y, z) = g
    · subst hg; exact .inr ⟨w, .refl _⟩
    · rcases ih with h | ⟨h, k⟩
      · exact .inl (h.tail ⟨s.1, hg⟩)
      · exact .inr ⟨h, k.tail s⟩

theorem Leans.irrefl {A : V → V → Prop} (e : V × V) : ¬ Leans A e e := fun h => h.1 h.2

theorem Leans.trans {A : V → V → Prop} {g f e : V × V} (he : A e.1 e.2) (hg : A g.1 g.2)
    (h1 : Leans A g f) (h2 : Leans A f e) : Leans A g e := by
  constructor
  · intro w
    rcases split (g := f) w with w | ⟨w1, w2⟩
    · exact h1.1 w
    · by_cases hge : g = e
      · subst hge; exact h1.1 h2.2
      · exact h2.1 ((w2.tail ⟨hg, hge⟩).trans w1)
  · rcases split (g := g) h2.2 with w | ⟨w1, w2⟩
    · exact w
    · have hef : e ≠ f := fun h => by subst h; exact h2.1 h2.2
      exact absurd ((w2.tail (z := e.2) ⟨he, hef⟩).trans w1) h1.1

/-- What a load-bearing arc looks like: a set of vertices left by that arc only. -/
theorem Bears.cut {A : V → V → Prop} (hA : Strong A) {e : V × V} (h : Bears A e) :
    ∃ S : V → Prop, S e.1 ∧ ¬ S e.2 ∧ ∀ x y, A x y → S x → ¬ S y → (x, y) = e := by
  refine ⟨fun x => Reach (Del A e) e.1 x, .refl _, ?_, ?_⟩
  · intro hb
    apply h.2
    intro x y
    have w := hA x y
    induction w with
    | refl => exact .refl _
    | @tail y z _ s ih =>
      by_cases hc : (y, z) = e
      · subst hc; exact ih.trans hb
      · exact ih.tail ⟨s, hc⟩
  · intro x y s hx hy
    exact Classical.byContradiction fun hc => hy (hx.tail ⟨s, hc⟩)

/-- THE LEMMA. Whatever enters such a set leans on the one arc that leaves it. -/
theorem leans_of_enters {A : V → V → Prop} (hA : Strong A) (hT : Thick A) {e f : V × V} (he : A e.1 e.2)
    {S : V → Prop} (ha : S e.1) (hb : ¬ S e.2) (hS : ∀ x y, A x y → S x → ¬ S y → (x, y) = e)
    (hc : ¬ S f.1) (hd : S f.2) : Leans A f e := by
  constructor
  · intro w
    obtain ⟨u, v, s, hu, hv⟩ := w.cross S hd hc
    exact s.2 (hS u v s.1 hu hv)
  · -- a second arc `g = (v, u)` enters `S`
    obtain ⟨u, v, s, hu, hv⟩ := (hT e f he).cross S ha hb
    rcases s with s | s
    · exact absurd (hS u v s.1 hu hv) s.2.1
    · -- from outside back to `v`, staying outside
      have out : ∀ x, Reach A e.2 x → ¬ S x → Reach (Del A f) e.2 x := by
        intro x w
        induction w with
        | refl => intro _; exact .refl _
        | @tail y z _ t ih =>
          intro hz
          by_cases hy : S y
          · have := hS y z t hy hz
            have : z = e.2 := by rw [← this]
            subst this; exact .refl _
          · exact (ih hy).tail ⟨t, fun h => hz (by have : z = f.2 := by rw [← h]
                                                   rw [this]; exact hd)⟩
      -- from `u` to the start of `e`, staying inside
      have ins : ∀ x, Reach A x e.1 → S x → Reach (Del A f) x e.1 := by
        intro x w
        refine Reach.head_ind (fun x => S x → Reach (Del A f) x e.1) (fun _ => .refl _) ?_ w
        intro x z t ih hx
        by_cases hz : S z
        · exact (Reach.one (R := Del A f) ⟨t, fun h => hc (by have : x = f.1 := by rw [← h]
                                                              rw [← this]; exact hx)⟩).trans (ih hz)
        · have := hS x z t hx hz
          have : x = e.1 := by rw [← this]
          subst this; exact .refl _
      exact ((out v (hA _ _) hv).tail ⟨s.1, s.2.2⟩).trans (ins u (hA _ _) hu)

/-- A finite nonempty list has a member below which there is no other, for any irreflexive transitive relation. -/
theorem exists_low {α : Type} (r : α → α → Prop) (J : List α) (hne : J ≠ [])
    (irr : ∀ a, ¬ r a a) (tr : ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, r a b → r b c → r a c) :
    ∃ e ∈ J, ∀ f ∈ J, ¬ r f e := by
  induction J with
  | nil => exact absurd rfl hne
  | cons x J ih =>
    by_cases hJ : J = []
    · subst hJ; exact ⟨x, by simp, by simpa using irr x⟩
    · obtain ⟨e, he, hl⟩ := ih hJ (fun a ha b hb c hc => tr a (by simp [ha]) b (by simp [hb]) c (by simp [hc]))
      by_cases hx : r x e
      · refine ⟨x, by simp, fun f hf hr => ?_⟩
        rcases List.mem_cons.1 hf with rfl | hf
        · exact irr _ hr
        · exact hl f hf (tr f (by simp [hf]) x (by simp) e (by simp [he]) hr hx)
      · refine ⟨e, by simp [he], fun f hf => ?_⟩
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hx
        · exact hl f hf

/-- Joined by an edge of `J` other than `e`, in either direction. -/
def Link (J : List (V × V)) (e : V × V) (x y : V) : Prop := ∃ f ∈ J, f ≠ e ∧ (f = (x, y) ∨ f = (y, x))

/-- Among any load-bearing arcs, one is a bridge: the others do not join its ends. -/
theorem exists_bridge {A : V → V → Prop} (hA : Strong A) (hT : Thick A) (J : List (V × V)) (hne : J ≠ [])
    (hJ : ∀ e ∈ J, Bears A e) : ∃ e ∈ J, ¬ Reach (Link J e) e.1 e.2 := by
  obtain ⟨e, he, hl⟩ := exists_low (Leans A) J hne Leans.irrefl
    (fun a ha b _ c hc h1 h2 => h1.trans (hJ c hc).1 (hJ a ha).1 h2)
  refine ⟨e, he, fun w => ?_⟩
  obtain ⟨S, ha, hb, hS⟩ := (hJ e he).cut hA
  obtain ⟨u, v, ⟨f, hf, hne, h⟩, hu, hv⟩ := w.cross S ha hb
  rcases h with rfl | rfl
  · exact hne (hS u v (hJ _ hf).1 hu hv)
  · exact hl _ hf (leans_of_enters hA hT (hJ e he).1 ha hb hS hv hu)

/-- A loop: `k ≥ 3` different vertices, each joined to the next and the last to the first by arcs with `P`. -/
structure IsLoop (P : V × V → Prop) (k : Nat) (v : Nat → V) : Prop where
  three : 3 ≤ k
  inj : ∀ i j, i < k → j < k → v i = v j → i = j
  step : ∀ i, i < k → P (v i, v ((i + 1) % k)) ∨ P (v ((i + 1) % k), v i)

theorem no_loop {A : V → V → Prop} (hA : Strong A) (hT : Thick A) (k : Nat) (v : Nat → V) :
    ¬ IsLoop (Bears A) k v := by
  intro L
  have k3 := L.three
  classical
  let a : Nat → V × V := fun i =>
    if Bears A (v i, v ((i + 1) % k)) then (v i, v ((i + 1) % k)) else (v ((i + 1) % k), v i)
  have ha : ∀ i, a i = (v i, v ((i + 1) % k)) ∨ a i = (v ((i + 1) % k), v i) := by
    intro i; by_cases h : Bears A (v i, v ((i + 1) % k)) <;> simp [a, h]
  have hb : ∀ i, i < k → Bears A (a i) := by
    intro i hi; by_cases h : Bears A (v i, v ((i + 1) % k))
    · simp [a, h]
    · simpa [a, h] using (L.step i hi).resolve_left h
  have md : ∀ i, (i + 1) % k < k := fun i => Nat.mod_lt _ (by omega)
  have sm : ∀ i, i < k → ((i + 1) % k = i + 1 ∧ i + 1 < k) ∨ ((i + 1) % k = 0 ∧ i + 1 = k) := by
    intro i hi
    by_cases h : i + 1 < k
    · exact .inl ⟨Nat.mod_eq_of_lt h, h⟩
    · have : i + 1 = k := by omega
      exact .inr ⟨by rw [this, Nat.mod_self], this⟩
  have hinj : ∀ i j, i < k → j < k → a i = a j → i = j := by
    intro i j hi hj h
    have e1 := L.inj i j hi hj
    have e2 := L.inj i _ hi (md j)
    have e3 := L.inj _ j (md i) hj
    have s1 := sm i hi
    have s2 := sm j hj
    rcases ha i with p | p <;> rcases ha j with q | q <;> rw [p, q] at h <;> injection h with h1 h2
    · exact e1 h1
    · have := e2 h1; have := e3 h2; omega
    · have := e2 h2; have := e3 h1; omega
    · exact e1 h2
  obtain ⟨e, he, hbr⟩ := exists_bridge hA hT ((List.range k).map a)
    (by intro h; have := congrArg List.length h; simp at this; omega)
    (by intro e he; simp at he; obtain ⟨i, hi, rfl⟩ := he; exact hb i hi)
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  -- the rest of the loop joins the ends of edge `i`
  have link : ∀ j, j < k → j ≠ i → Link ((List.range k).map a) (a i) (v j) (v ((j + 1) % k)) := by
    intro j hj hji
    exact ⟨a j, by simp only [List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩,
      fun h => hji (hinj j i hj hi h), ha j⟩
  have up : ∀ d j, j + d < k → (∀ t, j ≤ t → t < j + d → t ≠ i) →
      Reach (Link ((List.range k).map a) (a i)) (v j) (v (j + d)) := by
    intro d
    induction d with
    | zero => intro j _ _; exact .refl _
    | succ d ih =>
      intro j hj ht
      have s := link (j + d) (by omega) (ht _ (by omega) (by omega))
      rw [Nat.mod_eq_of_lt (by omega)] at s
      exact (ih j (by omega) (fun t h1 h2 => ht t h1 (by omega))).tail s
  have sym : ∀ x y, Link ((List.range k).map a) (a i) x y → Link ((List.range k).map a) (a i) y x := by
    rintro x y ⟨f, h1, h2, h3⟩; exact ⟨f, h1, h2, h3.symm⟩
  have w : Reach (Link ((List.range k).map a) (a i)) (v ((i + 1) % k)) (v i) := by
    rcases sm i hi with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]
      have w1 := up (k - 1 - (i + 1)) (i + 1) (by omega) (by intro t; omega)
      have w2 := link (k - 1) (by omega) (by omega)
      have w3 := up i 0 (by omega) (by intro t; omega)
      rw [show k - 1 + 1 = k by omega, Nat.mod_self] at w2
      rw [show i + 1 + (k - 1 - (i + 1)) = k - 1 by omega] at w1
      rw [Nat.zero_add] at w3
      exact (w1.tail w2).trans w3
    · rw [h]
      have w3 := up i 0 (by omega) (by intro t; omega)
      rwa [Nat.zero_add] at w3
  rcases ha i with p | p
  · have p1 : (a i).1 = v i := by rw [p]
    have p2 : (a i).2 = v ((i + 1) % k) := by rw [p]
    apply hbr; rw [p1, p2]; exact w.symm sym
  · have p1 : (a i).1 = v ((i + 1) % k) := by rw [p]
    have p2 : (a i).2 = v i := by rw [p]
    apply hbr; rw [p1, p2]; exact w

/-- Colouring argument: load-bearing arcs `J` leave at most `N - |J|` components. -/
theorem colours {A : V → V → Prop} (hA : Strong A) (hT : Thick A) (all : List V) (hall : ∀ x, x ∈ all) :
    ∀ n (J : List (V × V)), J.length = n → J.Nodup → (∀ e ∈ J, Bears A e) →
      ∃ (f : V → V) (l : List V), l.length + n = all.length ∧ (∀ x, f x ∈ l) ∧
        (∀ x y, f x = f y → Reach (fun x y => (x, y) ∈ J ∨ (y, x) ∈ J) x y) := by
  classical
  intro n
  induction n with
  | zero => intro J _ _ _; exact ⟨id, all, by simp, hall, fun x y h => by cases h; exact .refl _⟩
  | succ n ih =>
    intro J hn hnd hJ
    obtain ⟨e, he, hbr⟩ := exists_bridge hA hT J (by rintro rfl; simp at hn) hJ
    have hlen : (J.erase e).length = n := by rw [List.length_erase_of_mem he]; omega
    obtain ⟨f, l, h1, h2, h3⟩ := ih (J.erase e) hlen (hnd.erase e)
      (fun g hg => hJ g (List.mem_of_mem_erase hg))
    have hne : f e.1 ≠ f e.2 := by
      intro h
      apply hbr
      refine (h3 _ _ h).mono ?_
      rintro x y (h | h)
      · have := (hnd.mem_erase_iff).1 h; exact ⟨_, this.2, this.1, .inl rfl⟩
      · have := (hnd.mem_erase_iff).1 h; exact ⟨_, this.2, this.1, .inr rfl⟩
    have big : ∀ x y, f x = f y → Reach (fun x y => (x, y) ∈ J ∨ (y, x) ∈ J) x y := fun x y h =>
      (h3 x y h).mono fun x y h => h.imp List.mem_of_mem_erase List.mem_of_mem_erase
    have se : Reach (fun x y => (x, y) ∈ J ∨ (y, x) ∈ J) e.1 e.2 := .one (.inl he)
    have es : Reach (fun x y => (x, y) ∈ J ∨ (y, x) ∈ J) e.2 e.1 := .one (.inr he)
    refine ⟨fun x => if f x = f e.1 then f e.2 else f x, l.erase (f e.1), ?_, ?_, ?_⟩
    · rw [List.length_erase_of_mem (h2 _)]
      have := List.length_pos_of_mem (h2 e.1)
      omega
    · intro x
      by_cases h : f x = f e.1
      · simp only [h, ite_true]; exact (List.mem_erase_of_ne hne.symm).2 (h2 _)
      · simp only [h, ite_false]; exact (List.mem_erase_of_ne h).2 (h2 _)
    · intro x y h
      by_cases hx : f x = f e.1 <;> by_cases hy : f y = f e.1 <;> simp only [hx, hy, ite_true, ite_false] at h
      · exact big x y (hx.trans hy.symm)
      · exact ((big _ _ hx).trans se).trans (big _ _ h)
      · exact ((big _ _ h).trans es).trans (big _ _ hy.symm)
      · exact big x y h

theorem count_le {A : V → V → Prop} (hA : Strong A) (hT : Thick A) (all : List V) (hall : ∀ x, x ∈ all)
    (x0 : V) (J : List (V × V)) (hnd : J.Nodup) (hJ : ∀ e ∈ J, Bears A e) : J.length + 1 ≤ all.length := by
  obtain ⟨f, l, h1, h2, _⟩ := colours hA hT all hall _ J rfl hnd hJ
  have := List.length_pos_of_mem (h2 x0)
  omega

end Loop

/-! ## Part 2: cloths -/

namespace Cloth.Bearing
open Loop

variable {m n : Nat}

/-- The definition, turned round: every set of threads but none and all has a thread under one outside the set. -/
theorem hangs_form (c : Cloth m n) : HangsTogether c ↔
    ∀ S : Thread m n → Prop, (∃ x, S x) → (∃ x, ¬ S x) → ∃ x y, S x ∧ ¬ S y ∧ Over c y x := by
  constructor
  · intro h S hx hy
    refine Classical.byContradiction fun hno => h ⟨S, hx, hy, fun a b ha hb hab => ?_⟩
    have key : ¬ Over c b a := fun o => hno ⟨a, b, ha, hb, o⟩
    cases a <;> cases b <;> simp_all [Cross, Over]
  · rintro h ⟨S, hx, hy, top⟩
    obtain ⟨a, b, ha, hb, o⟩ := h S hx hy
    cases a <;> cases b <;> first | exact o.elim | skip
    all_goals
      have := top _ _ ha hb trivial
      simp_all [Over]

theorem hangs_iff (c : Cloth m n) : HangsTogether c ↔ Strong (Over c) := by
  rw [hangs_form]
  constructor
  · intro h x y
    refine Classical.byContradiction fun hy => ?_
    obtain ⟨u, v, hu, hv, s⟩ := h (fun z => ¬ Reach (Over c) x z) ⟨y, hy⟩ ⟨x, fun h => h (.refl _)⟩
    exact hu ((Classical.not_not.1 hv).tail s)
  · rintro h S ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨u, v, s, hu, hv⟩ := (h y x).cross (fun z => ¬ S z) hy (fun h => h hx)
    exact ⟨v, u, Classical.not_not.1 hv, hu, s⟩

/-- The arc of a crossing, from the upper thread to the lower one. -/
def arc (c : Cloth m n) (i : Fin m) (j : Fin n) : Thread m n × Thread m n :=
  if c i j then (.warp i, .weft j) else (.weft j, .warp i)

theorem bears_of_loadBearing {c : Cloth m n} {i : Fin m} {j : Fin n} (h : LoadBearing c i j) :
    Bears (Over c) (arc c i j) := by
  refine ⟨by cases hc : c i j <;> simp [arc, hc, Over], fun hs => h ((hangs_iff _).2 fun x y => (hs x y).mono ?_)⟩
  intro x y s
  have key : ∀ i' j', ¬ (i' = i ∧ j' = j) → flip c i j i' j' = c i' j' := fun i' j' h => by simp [flip, h]
  cases x with
  | warp i' => cases y with
    | warp => exact s.1.elim
    | weft j' =>
      have s1 : c i' j' = true := s.1
      show flip c i j i' j' = true
      rw [key]; exact s1
      rintro ⟨rfl, rfl⟩; exact s.2 (by simp [arc, s1])
  | weft j' => cases y with
    | weft => exact s.1.elim
    | warp i' =>
      have s1 : c i' j' = false := s.1
      show flip c i j i' j' = false
      rw [key]; exact s1
      rintro ⟨rfl, rfl⟩; exact s.2 (by simp [arc, s1])

/-- Two crossings are the same as soon as they have the same two threads. -/
theorem arc_inj {c : Cloth m n} {i i' : Fin m} {j j' : Fin n} (h : arc c i j = arc c i' j') : i = i' ∧ j = j' := by
  cases h1 : c i j <;> cases h2 : c i' j' <;> simp_all [arc]

theorem two_more {k : Nat} (h : 3 ≤ k) (a : Fin k) : ∃ x y : Fin k, x ≠ a ∧ y ≠ a ∧ x ≠ y := by
  have := a.isLt
  by_cases h0 : a.val = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩
  · by_cases h1 : a.val = 1
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]⟩

/-- With three threads each way, every crossing has two detours `warp i, weft y, warp x, weft j` with nothing in common. -/
theorem thick (hm : 3 ≤ m) (hn : 3 ≤ n) (c : Cloth m n) : Thick (Over c) := by
  -- every arc is the arc of a crossing
  have isArc : ∀ e : Thread m n × Thread m n, Over c e.1 e.2 → ∃ i j, e = arc c i j := by
    rintro ⟨x, y⟩ h
    cases x <;> cases y <;> first | exact h.elim | skip
    · rename_i i j; have h : c i j = true := h; exact ⟨i, j, by simp [arc, h]⟩
    · rename_i j i; have h : c i j = false := h; exact ⟨i, j, by simp [arc, h]⟩
  intro e f he
  obtain ⟨i, j, rfl⟩ := isArc e he
  obtain ⟨x1, x2, hx1, hx2, hx⟩ := two_more hm i
  obtain ⟨y1, y2, hy1, hy2, hy⟩ := two_more hn j
  let R : Thread m n → Thread m n → Prop := fun x y =>
    (Over c x y ∧ (x, y) ≠ arc c i j ∧ (x, y) ≠ f) ∨ (Over c y x ∧ (y, x) ≠ arc c i j ∧ (y, x) ≠ f)
  have sym : ∀ x y, R x y → R y x := fun x y h => Or.symm h
  have edge : ∀ i' j', ¬ (i' = i ∧ j' = j) → arc c i' j' ≠ f → R (.warp i') (.weft j') := by
    intro i' j' h1 h2
    have h1 : arc c i' j' ≠ arc c i j := fun h => h1 (arc_inj h)
    cases hc : c i' j' <;> simp only [arc, hc, ite_true] at h1 h2
    · exact .inr ⟨hc, h1, h2⟩
    · exact .inl ⟨hc, h1, h2⟩
  have way : ∀ x y, x ≠ i → y ≠ j → arc c i y ≠ f → arc c x y ≠ f → arc c x j ≠ f →
      Reach R (.warp i) (.weft j) := by
    intro x y hx hy h1 h2 h3
    exact ((Reach.one (edge i y (by simp [hy]) h1)).tail (sym _ _ (edge x y (by simp [hx]) h2))).tail
      (edge x j (by simp [hx]) h3)
  have main : Reach R (.warp i) (.weft j) := by
    by_cases h1 : arc c i y1 ≠ f ∧ arc c x1 y1 ≠ f ∧ arc c x1 j ≠ f
    · exact way x1 y1 hx1 hy1 h1.1 h1.2.1 h1.2.2
    · have : ∃ i' j', arc c i' j' = f ∧ i' ≠ x2 ∧ j' ≠ y2 := by
        by_cases a1 : arc c i y1 = f
        · exact ⟨_, _, a1, hx2.symm, hy⟩
        · by_cases a2 : arc c x1 y1 = f
          · exact ⟨_, _, a2, hx, hy⟩
          · by_cases a3 : arc c x1 j = f
            · exact ⟨_, _, a3, hx, hy2.symm⟩
            · exact absurd ⟨a1, a2, a3⟩ h1
      obtain ⟨i', j', rfl, h2, h3⟩ := this
      exact way x2 y2 hx2 hy2 (fun h => h3 (arc_inj h).2.symm) (fun h => h2 (arc_inj h).1.symm)
        (fun h => h2 (arc_inj h).1.symm)
  show Reach R (arc c i j).1 (arc c i j).2
  cases hc : c i j <;> simp only [arc, hc, ite_true]
  · exact main.symm sym
  · exact main

/-- MAIN THEOREM. In a cloth that hangs together, with at least three threads each way,
    the load-bearing crossings close no loop. -/
theorem load_bearing_no_loop (hm : 3 ≤ m) (hn : 3 ≤ n) (c : Cloth m n) (hc : HangsTogether c) :
    ¬ ∃ k v, LoadBearingLoop c k v := by
  rintro ⟨k, v, L⟩
  refine no_loop ((hangs_iff c).1 hc) (thick hm hn c) k v ⟨L.three, L.inj, fun t ht => ?_⟩
  obtain ⟨i, j, hb, h⟩ := L.step t ht
  have hb := bears_of_loadBearing hb
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> cases hc : c i j <;> simp only [arc, hc, ite_true] at hb
  · exact .inr hb
  · exact .inl hb
  · exact .inl hb
  · exact .inr hb

/-- Hence at most `m + n - 1` crossings are load-bearing. -/
theorem load_bearing_count (hm : 3 ≤ m) (hn : 3 ≤ n) (c : Cloth m n) (hc : HangsTogether c)
    (J : List (Fin m × Fin n)) (hnd : J.Nodup) (hJ : ∀ p ∈ J, LoadBearing c p.1 p.2) : J.length + 1 ≤ m + n := by
  have h := count_le ((hangs_iff c).1 hc) (thick hm hn c)
    ((List.finRange m).map Thread.warp ++ (List.finRange n).map Thread.weft)
    (by intro x; cases x <;> simp) (.warp ⟨0, by omega⟩) (J.map fun p => arc c p.1 p.2)
    (by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact hnd.imp fun h h' => h (Prod.ext (arc_inj h').1 (arc_inj h').2))
    (by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      exact bears_of_loadBearing (hJ p hp))
  simpa using h

/-! ### The bound is reached, and two warps are different -/

/-- A cloth in which some thread is never on top, or never below, falls apart. -/
theorem not_hangs {c : Cloth m n} (x y : Thread m n) (hxy : x ≠ y)
    (h : (∀ z, ¬ Over c x z) ∨ (∀ z, ¬ Over c z x)) : ¬ HangsTogether c := by
  intro hc
  have hc := (hangs_form c).1 hc
  rcases h with h | h
  · obtain ⟨u, v, _, hv, s⟩ := hc (fun z => z ≠ x) ⟨y, hxy.symm⟩ ⟨x, by simp⟩
    rw [Classical.not_not.1 hv] at s; exact h _ s
  · obtain ⟨u, v, hu, _, s⟩ := hc (fun z => z = x) ⟨x, rfl⟩ ⟨y, hxy.symm⟩
    rw [hu] at s; exact h _ s

/-- Four bundles in a ring: warp 0, weft 0, the other warps, the other wefts. -/
def ring (m n : Nat) : Cloth m n := fun i j => decide (i.val = 0 ↔ j.val = 0)

theorem ring_hangs (hm : 2 ≤ m) (hn : 2 ≤ n) : HangsTogether (ring m n) := by
  rw [hangs_iff]
  let p : Thread m n := .warp ⟨0, by omega⟩
  let q : Thread m n := .weft ⟨0, by omega⟩
  let i1 : Thread m n := .warp ⟨1, by omega⟩
  let j1 : Thread m n := .weft ⟨1, by omega⟩
  have pq : Reach (Over (ring m n)) p q := .one (by simp [p, q, Over, ring])
  have qi : ∀ i : Fin m, i.val ≠ 0 → Over (ring m n) q (.warp i) := by intro i hi; simp [q, Over, ring, hi]
  have ij : ∀ (i : Fin m) (j : Fin n), i.val ≠ 0 → j.val ≠ 0 → Over (ring m n) (.warp i) (.weft j) := by
    intro i j hi hj; simp [Over, ring, hi, hj]
  have jp : ∀ j : Fin n, j.val ≠ 0 → Over (ring m n) (.weft j) p := by intro j hj; simp [p, Over, ring, hj]
  have qp : Reach (Over (ring m n)) q p := ((Reach.one (qi ⟨1, by omega⟩ (by simp))).tail
    (ij ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp))).tail (jp _ (by simp))
  have to : ∀ x, Reach (Over (ring m n)) x p := by
    intro x; cases x with
    | warp i =>
      by_cases hi : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [this]; exact .refl _
      · exact (Reach.one (ij i ⟨1, by omega⟩ hi (by simp))).tail (jp _ (by simp))
    | weft j =>
      by_cases hj : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [this]; exact qp
      · exact .one (jp j hj)
  have fro : ∀ x, Reach (Over (ring m n)) p x := by
    intro x; cases x with
    | warp i =>
      by_cases hi : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [this]; exact .refl _
      · exact pq.tail (qi i hi)
    | weft j =>
      by_cases hj : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [this]; exact pq
      · exact (pq.tail (qi ⟨1, by omega⟩ (by simp))).tail (ij _ j (by simp) hj)
  exact fun x y => (to x).trans (fro y)

/-- In that cloth every crossing on warp 0 or on weft 0 is load-bearing: `m + n - 1` crossings. -/
theorem ring_loadBearing (i : Fin m) (j : Fin n) (h : i.val = 0 ∨ j.val = 0) :
    LoadBearing (ring m n) i j := by
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · -- warp 0 is no longer over anything
      refine not_hangs (.warp i) (.weft j) (by simp) (.inl ?_)
      intro z; cases z with
      | warp => exact id
      | weft j' =>
        by_cases e : j' = j
        · subst e; simp [Over, flip, ring, hi, hj]
        · have : j'.val ≠ 0 := fun h => e (Fin.ext (by omega))
          simp [Over, flip, ring, hi, e, this]
    · -- weft j is no longer over anything
      refine not_hangs (.weft j) (.warp i) (by simp) (.inl ?_)
      intro z; cases z with
      | weft => exact id
      | warp i' =>
        by_cases e : i' = i
        · subst e; simp [Over, flip, ring, hi, hj]
        · have : i'.val ≠ 0 := fun h => e (Fin.ext (by omega))
          simp [Over, flip, ring, hj, e, this]
  · have hj : j.val = 0 := h.resolve_left hi
    -- nothing is over warp i any longer
    refine not_hangs (.warp i) (.weft j) (by simp) (.inr ?_)
    intro z; cases z with
    | warp => exact id
    | weft j' =>
      by_cases e : j' = j
      · subst e; simp [Over, flip, ring, hi, hj]
      · have : j'.val ≠ 0 := fun h => e (Fin.ext (by omega))
        simp [Over, flip, ring, hi, e, this]

theorem bound_reached (hm : 2 ≤ m) (hn : 2 ≤ n) : ∃ c : Cloth m n, HangsTogether c ∧
    ∃ J : List (Fin m × Fin n), J.Nodup ∧ J.length + 1 = m + n ∧ ∀ p ∈ J, LoadBearing c p.1 p.2 := by
  refine ⟨ring m n, ring_hangs hm hn, (List.finRange m).map (fun i => (i, ⟨0, by omega⟩)) ++
    ((List.finRange n).filter (fun j => j ≠ ⟨0, by omega⟩)).map (fun j => (⟨0, by omega⟩, j)), ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.nodup_finRange m).imp fun h h' => h (Prod.ext_iff.1 h').1
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact ((List.nodup_finRange n).filter _).imp fun h h' => h (Prod.ext_iff.1 h').2
    · intro a ha b hb hab
      simp only [List.mem_map, List.mem_filter] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hb
      have := (Prod.ext_iff.1 hab).2
      simp at this hj
      exact hj this.symm
  · have : ((List.finRange n).filter (fun j => j ≠ ⟨0, by omega⟩)).length = n - 1 := by
      have h := (List.nodup_finRange n).erase_eq_filter (⟨0, by omega⟩ : Fin n)
      have h2 := List.length_erase_of_mem (List.mem_finRange (⟨0, by omega⟩ : Fin n))
      rw [h, List.length_finRange] at h2
      rw [← h2]; congr 1
    rw [List.length_append, List.length_map, List.length_map, this, List.length_finRange]; omega
  · intro p hp
    rcases List.mem_append.1 hp with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact ring_loadBearing _ _ (.inr rfl)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; exact ring_loadBearing _ _ (.inl rfl)

/-- With only two warps every crossing is load-bearing. -/
theorem two_warps (c : Cloth 2 n) (hc : HangsTogether c) (i : Fin 2) (j : Fin n) : LoadBearing c i j := by
  have a : ¬ ((∀ z, ¬ Over c (.weft j) z) ∨ (∀ z, ¬ Over c z (.weft j))) :=
    fun h => not_hangs (.weft j) (.warp i) (by simp) h hc
  have ne : c 0 j ≠ c 1 j := by
    intro h
    apply a
    cases h0 : c 0 j <;> rw [h0] at h
    · right; intro z; cases z with
      | weft => exact id
      | warp i' => show ¬ c i' j = true; match i' with
        | 0 => simp [h0]
        | 1 => simp [← h]
    · left; intro z; cases z with
      | weft => exact id
      | warp i' => show ¬ c i' j = false; match i' with
        | 0 => simp [h0]
        | 1 => simp [← h]
  have eq : flip c i j 0 j = flip c i j 1 j := by
    match i with
    | 0 => cases h0 : c 0 j <;> cases h1 : c 1 j <;> simp_all [flip]
    | 1 => cases h0 : c 0 j <;> cases h1 : c 1 j <;> simp_all [flip]
  refine not_hangs (.weft j) (.warp i) (by simp) ?_
  cases h0 : flip c i j 0 j <;> rw [h0] at eq
  · right; intro z; cases z with
    | weft => exact id
    | warp i' => show ¬ flip c i j i' j = true; match i' with
      | 0 => simp [h0]
      | 1 => simp [← eq]
  · left; intro z; cases z with
    | weft => exact id
    | warp i' => show ¬ flip c i j i' j = false; match i' with
      | 0 => simp [h0]
      | 1 => simp [← eq]

end Cloth.Bearing
