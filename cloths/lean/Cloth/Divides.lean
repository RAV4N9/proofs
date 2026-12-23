import Cloth.Orbit
namespace Cloth

/-! ## Repeating warps changes nothing -/

/-- Lay out the warps of `c` again, with repeats allowed but every warp used: warp `i` of the new cloth is a
copy of warp `f i` of `c`. The new cloth hangs together exactly when `c` does. -/
theorem hangsTogether_repeat {m m' n : Nat} (hn : 1 ≤ n) (f : Fin m' → Fin m) (hf : ∀ i, ∃ i', f i' = i)
    (c : Cloth m n) : HangsTogether (fun i => c (f i)) ↔ HangsTogether c := by
  constructor
  · rintro h ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, top⟩
    -- pull `S` back along `f`
    let S' : Thread m' n → Prop := fun
      | .warp i => S (.warp (f i))
      | .weft j => S (.weft j)
    refine h ⟨S', ?_, ?_, ?_⟩
    · cases a with
      | warp i => obtain ⟨i', rfl⟩ := hf i; exact ⟨.warp i', ha⟩
      | weft j => exact ⟨.weft j, ha⟩
    · cases b with
      | warp i => obtain ⟨i', rfl⟩ := hf i; exact ⟨.warp i', hb⟩
      | weft j => exact ⟨.weft j, hb⟩
    · intro x y hx hy hxy
      cases x with
      | warp i =>
        cases y with
        | warp => exact hxy
        | weft j => exact top (.warp (f i)) (.weft j) hx hy trivial
      | weft j =>
        cases y with
        | warp i => exact top (.weft j) (.warp (f i)) hx hy trivial
        | weft => exact hxy
  · rintro h ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, top⟩
    by_cases hB : ∀ j, S (.weft j)
    · -- all wefts are in `S`: take the warps all of whose copies are in `S`
      let S' : Thread m n → Prop := fun
        | .warp i => ∀ i', f i' = i → S (.warp i')
        | .weft _ => True
      refine h ⟨S', ⟨.weft ⟨0, hn⟩, trivial⟩, ?_, ?_⟩
      · cases b with
        | warp i => exact ⟨.warp (f i), fun h => hb (h i rfl)⟩
        | weft j => exact absurd (hB j) hb
      · intro x y hx hy hxy
        cases x with
        | warp i =>
          cases y with
          | warp => exact hxy
          | weft j => exact absurd trivial hy
        | weft j =>
          cases y with
          | warp i =>
            obtain ⟨i', hi'⟩ := Classical.not_forall.mp hy
            obtain ⟨e, hi'⟩ := Classical.not_imp.mp hi'
            subst e
            exact top (.weft j) (.warp i') (hB j) (fun h => hi' fun _ => h) trivial
          | weft => exact hxy
    · -- some weft is not in `S`: take the warps some copy of which is in `S`
      obtain ⟨j0, hj0⟩ := Classical.not_forall.mp hB
      let S' : Thread m n → Prop := fun
        | .warp i => ∃ i', f i' = i ∧ S (.warp i')
        | .weft j => S (.weft j)
      refine h ⟨S', ?_, ⟨.weft j0, hj0⟩, ?_⟩
      · cases a with
        | warp i => exact ⟨.warp (f i), i, rfl, ha⟩
        | weft j => exact ⟨.weft j, ha⟩
      · intro x y hx hy hxy
        cases x with
        | warp i =>
          cases y with
          | warp => exact hxy
          | weft j =>
            obtain ⟨i', e, hi'⟩ := hx
            subst e
            exact top (.warp i') (.weft j) hi' hy trivial
        | weft j =>
          cases y with
          | warp i =>
            obtain ⟨i', e⟩ := hf i
            subst e
            exact top (.weft j) (.warp i') hx (fun h => hy ⟨i', rfl, h⟩) trivial
          | weft => exact hxy

/-! ## Rotating the first `p` of `p + k` warps -/

/-- Send `i` to `i + 1` modulo `p` when `i < p`, and leave the other numbers alone. -/
def rot (p k : Nat) (i : Fin (p + k)) : Fin (p + k) :=
  if h : i.1 < p then ⟨(i.1 + 1) % p, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right p k)⟩ else i

theorem rot_val_lt {p k : Nat} (i : Fin (p + k)) (h : i.1 < p) : (rot p k i).1 = (i.1 + 1) % p := by
  simp [rot, h]

theorem rot_val_ge {p k : Nat} (i : Fin (p + k)) (h : ¬ i.1 < p) : (rot p k i).1 = i.1 := by
  simp [rot, h]

theorem iter_rot_val (p k t : Nat) (i : Fin (p + k)) :
    (iter (rot p k) t i).1 = if i.1 < p then (i.1 + t) % p else i.1 := by
  induction t with
  | zero =>
    split
    · next h => simp [iter, Nat.mod_eq_of_lt h]
    · rfl
  | succ t ih =>
    simp only [iter]
    by_cases h : i.1 < p
    · simp only [h, ite_true] at ih ⊢
      have h1 : (iter (rot p k) t i).1 < p := by rw [ih]; exact Nat.mod_lt _ (by omega)
      rw [rot_val_lt _ h1, ih, Nat.mod_add_mod, Nat.add_assoc]
    · simp only [h, ite_false] at ih ⊢
      have h1 : ¬ (iter (rot p k) t i).1 < p := by rw [ih]; exact h
      rw [rot_val_ge _ h1, ih]

theorem iter_rot_self (p k : Nat) (i : Fin (p + k)) : iter (rot p k) p i = i := by
  apply Fin.ext
  rw [iter_rot_val]
  split
  · next h => rw [Nat.add_mod_right, Nat.mod_eq_of_lt h]
  · rfl

/-- Rotate the first `p` warps of a cloth. -/
def rotate (p k : Nat) {n : Nat} (c : Cloth (p + k) n) : Cloth (p + k) n := fun i => c (rot p k i)

theorem iter_rotate (p k : Nat) {n : Nat} (c : Cloth (p + k) n) (t : Nat) :
    iter (rotate p k) t c = fun i => c (iter (rot p k) t i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    show iter (rotate p k) t c (rot p k i) = _
    rw [ih]
    show c (iter (rot p k) t (iter (rot p k) 1 i)) = _
    rw [← iter_add]

/-- Send the first `p` warps to warp `0`, and the others in order to `1, ..., k`. -/
def squash (p k : Nat) (i : Fin (p + k)) : Fin (1 + k) :=
  if h : i.1 < p then ⟨0, by omega⟩ else ⟨i.1 - p + 1, by omega⟩

/-- A choice of one warp in each class of `squash`. -/
def pick (p k : Nat) (hp : 1 ≤ p) (i : Fin (1 + k)) : Fin (p + k) :=
  if h : i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 - 1 + p, by omega⟩

theorem squash_pick (p k : Nat) (hp : 1 ≤ p) (i : Fin (1 + k)) : squash p k (pick p k hp i) = i := by
  apply Fin.ext
  unfold pick
  split
  · next h => simp [squash, h, show 0 < p by omega]
  · next h =>
    have h1 : ¬ i.1 - 1 + p < p := by omega
    simp only [squash, h1, ↓reduceDIte]; omega

theorem squash_rot (p k : Nat) (i : Fin (p + k)) : squash p k (rot p k i) = squash p k i := by
  by_cases h : i.1 < p
  · have : (i.1 + 1) % p < p := Nat.mod_lt _ (by omega)
    simp [squash, rot, h, this]
  · simp [rot, h]

/-- A cloth that the rotation fixes has its first `p` warps equal. -/
theorem eq_of_rotate_eq {p k n : Nat} (hp : 1 ≤ p) {c : Cloth (p + k) n} (h : rotate p k c = c) :
    c = fun i => c (pick p k hp (squash p k i)) := by
  have h0 : ∀ t, iter (rotate p k) t c = c := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [iter, ih, h]
  funext i
  by_cases hi : i.1 < p
  · have h1 := congrFun (h0 i.1) ⟨0, by omega⟩
    rw [iter_rotate] at h1
    have h2 : iter (rot p k) i.1 ⟨0, by omega⟩ = i := by
      apply Fin.ext
      rw [iter_rot_val]
      simp [show 0 < p by omega, Nat.mod_eq_of_lt hi]
    simp only [h2] at h1
    simpa [squash, pick, hi] using h1
  · congr 1
    apply Fin.ext
    simp [squash, pick, hi]; omega

/-! ## The theorems -/

theorem s_add_prime {p : Nat} (hp : IsPrime p) (k : Nat) {n : Nat} (hn : 1 ≤ n) :
    ∃ q, s (p + k) n = s (1 + k) n + p * q := by
  let _ : DecidableEq (Cloth (p + k) n) := fun _ _ => Classical.propDecidable _
  have hp1 : 1 ≤ p := Nat.le_of_succ_le hp.1
  let L := (allCloths (p + k) n).filter fun c => HangsTogether c
  have hL : L.Nodup := (nodup_allCloths _ _).filter _
  have hmem : ∀ c, c ∈ L ↔ HangsTogether c := by intro c; simp [L, mem_allCloths]
  have hsurj : ∀ i, ∃ i', rot p k i' = i := fun i => ⟨iter (rot p k) (p - 1) i, by
    have h := iter_rot_self p k i
    have h1 : iter (rot p k) (1 + (p - 1)) i = i := by rw [show 1 + (p - 1) = p by omega]; exact h
    rw [iter_add] at h1
    exact h1⟩
  obtain ⟨q, hq⟩ := orbit_count hp (rotate p k) L.length L (Nat.le_refl _) hL
    (fun c hc => (hmem _).mpr ((hangsTogether_repeat hn _ hsurj c).mpr ((hmem c).mp hc)))
    (fun c _ => by rw [iter_rotate]; funext i; rw [iter_rot_self])
  refine ⟨q, ?_⟩
  have hfix : (L.filter fun c => rotate p k c = c).length = s (1 + k) n := by
    let M := (allCloths (1 + k) n).filter fun c => HangsTogether c
    have hM : ∀ c, c ∈ M ↔ HangsTogether c := by intro c; simp [M, mem_allCloths]
    have hsq : ∀ i, ∃ i', squash p k i' = i := fun i => ⟨_, squash_pick p k hp1 i⟩
    have : (L.filter fun c => rotate p k c = c).Perm (M.map fun d i => d (squash p k i)) := by
      rw [List.perm_ext_iff_of_nodup (hL.filter _)]
      · intro c
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_map, hmem, hM]
        constructor
        · rintro ⟨hc, hr⟩
          have e := eq_of_rotate_eq hp1 hr
          refine ⟨fun i => c (pick p k hp1 i), ?_, e.symm⟩
          rw [← hangsTogether_repeat hn _ hsq]
          rw [e] at hc
          exact hc
        · rintro ⟨d, hd, rfl⟩
          refine ⟨(hangsTogether_repeat hn _ hsq d).mpr hd, ?_⟩
          funext i
          simp only [rotate, squash_rot]
      · show List.Pairwise _ _
        rw [List.pairwise_map]
        refine ((nodup_allCloths (1 + k) n).filter _).imp ?_
        intro d e hde h
        apply hde
        funext i
        have := congrFun h (pick p k hp1 i)
        simpa only [squash_pick] using this
    rw [this.length_eq, List.length_map]
    rfl
  rw [← hfix]
  exact hq

/-- A single warp never hangs together with any wefts. -/
theorem s_one {n : Nat} (hn : 1 ≤ n) : s 1 n = 0 := by
  unfold s
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro c _
  simp only [decide_eq_true_eq]
  intro h
  by_cases hall : ∀ j, c 0 j = true
  · -- the warp lies on top of everything
    refine h ⟨fun | .warp _ => True | .weft _ => False, ⟨.warp 0, trivial⟩, ⟨.weft ⟨0, hn⟩, id⟩, ?_⟩
    intro x y hx hy hxy
    cases x with
    | warp i =>
      cases y with
      | warp => exact hxy
      | weft j => rw [show i = 0 from Subsingleton.elim _ _]; exact hall j
    | weft => exact hx.elim
  · -- some weft lies over the warp: that weft alone is on top
    obtain ⟨j0, hj0⟩ := Classical.not_forall.mp hall
    refine h ⟨fun | .warp _ => False | .weft j => j = j0, ⟨.weft j0, rfl⟩, ⟨.warp 0, id⟩, ?_⟩
    intro x y hx hy hxy
    cases x with
    | warp => exact hx.elim
    | weft j =>
      cases y with
      | warp i =>
        rw [show i = 0 from Subsingleton.elim _ _]
        have : j = j0 := hx
        subst this
        simpa [Over] using hj0
      | weft => exact hxy

/-- **The step.** For `p` prime, `m ≥ 1` and `n ≥ 1`, `p` divides `s (m + p - 1) n - s m n` (as integers). -/
theorem prime_dvd_sub (p m n : Nat) (hp : IsPrime p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (p : Int) ∣ (s (m + p - 1) n : Int) - (s m n : Int) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 1 + k := ⟨m - 1, by omega⟩
  obtain ⟨q, hq⟩ := s_add_prime hp k hn
  rw [show 1 + k + p - 1 = p + k by omega, hq]
  exact ⟨q, by simp; omega⟩

/-- **The theorem.** If `p` is prime, `p - 1` divides `m - 1`, `m ≥ 1` and `n ≥ 1`, then `p` divides the number
of `m` by `n` cloths that hang together. -/
theorem prime_dvd_s (p m n : Nat) (hp : IsPrime p) (hpm : (p - 1) ∣ (m - 1)) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    p ∣ s m n := by
  have hp2 := hp.1
  obtain ⟨t, ht⟩ := hpm
  obtain rfl : m = 1 + (p - 1) * t := by omega
  clear ht hm
  induction t with
  | zero => simp [s_one hn]
  | succ t ih =>
    obtain ⟨q, hq⟩ := s_add_prime hp ((p - 1) * t) hn
    rw [show 1 + (p - 1) * (t + 1) = p + (p - 1) * t by rw [Nat.mul_succ]; omega, hq]
    exact Nat.dvd_add ih ⟨q, rfl⟩

theorem prod_dvd {N : Nat} : ∀ L : List Nat, L.Nodup → (∀ p ∈ L, IsPrime p ∧ p ∣ N) →
    L.foldr (· * ·) 1 ∣ N ∧ ∀ q, IsPrime q → q ∉ L → Nat.Coprime q (L.foldr (· * ·) 1)
  | [], _, _ => ⟨Nat.one_dvd _, fun q _ _ => Nat.coprime_one_right q⟩
  | p :: L, hL, h => by
    obtain ⟨hpL, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨h1, h2⟩ := prod_dvd L hL fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp, hpN⟩ := h p List.mem_cons_self
    refine ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (h2 p hp hpL) hpN h1, ?_⟩
    intro q hq hqL
    simp only [List.mem_cons, not_or] at hqL
    refine Nat.Coprime.mul_right ?_ (h2 q hq hqL.2)
    rcases hp.2 _ (Nat.gcd_dvd_right q p) with e | e
    · exact e
    · rcases hq.2 _ (Nat.gcd_dvd_left q p) with e' | e'
      · exact e'
      · exact absurd (e'.symm.trans e) hqL.1

/-- **All primes at once.** `D m` divides `s m n` for all `m, n ≥ 1`. -/
theorem D_dvd_s (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) : D m ∣ s m n := by
  refine (prod_dvd _ (List.nodup_range.filter _) ?_).1
  intro p hp
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  exact ⟨hp.2.1, prime_dvd_s p m n hp.2.1 hp.2.2 hm hn⟩

end Cloth
