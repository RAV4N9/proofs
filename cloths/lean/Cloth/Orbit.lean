import Cloth.Defs
/-! If a map `r` with `r^p = id`, `p` prime, acts on a finite set, then the size of the set and the number of
fixed points differ by a multiple of `p`. -/
namespace Cloth
variable {α : Type}

/-- `r` applied `t` times. -/
def iter (r : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => r (iter r t x)

theorem iter_add (r : α → α) (a b : Nat) (x : α) : iter r (a + b) x = iter r a (iter r b x) := by
  induction a with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_add]; simp [iter, ih]

theorem iter_mul_fix {r : α → α} {a : Nat} {x : α} (h : iter r a x = x) (k : Nat) : iter r (a * k) x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, iter_add, h, ih]

theorem iter_mod {r : α → α} {a : Nat} {x : α} (h : iter r a x = x) (b : Nat) :
    iter r (b % a) x = iter r b x := by
  conv => rhs; rw [← Nat.mod_add_div b a, iter_add, iter_mul_fix h]

theorem iter_gcd (r : α → α) (x : α) (a b : Nat) :
    iter r a x = x → iter r b x = x → iter r (Nat.gcd a b) x = x := by
  induction a, b using Nat.gcd.induction with
  | H0 n => intro _ h; simpa using h
  | H1 m n hm ih =>
    intro ha hb
    rw [Nat.gcd_rec]
    exact ih (by rw [iter_mod ha, hb]) ha

theorem IsPrime.gcd_eq_one {p d : Nat} (hp : IsPrime p) (h0 : 0 < d) (hd : d < p) : Nat.gcd d p = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_right d p) with h | h
  · exact h
  · have := Nat.le_of_dvd h0 (Nat.gcd_dvd_left d p)
    omega

theorem orbit_count [DecidableEq α] {p : Nat} (hp : IsPrime p) (r : α → α) :
    ∀ (N : Nat) (L : List α), L.length ≤ N → L.Nodup → (∀ x ∈ L, r x ∈ L) → (∀ x ∈ L, iter r p x = x) →
      ∃ q, L.length = (L.filter fun x => r x = x).length + p * q := by
  have hp2 := hp.1
  intro N
  induction N with
  | zero =>
    intro L hN _ _ _
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; exact ⟨0, rfl⟩
  | succ N ih =>
    intro L hN hL hr hper
    by_cases hall : ∀ x ∈ L, r x = x
    · refine ⟨0, ?_⟩
      have : (L.filter fun x => r x = x).length = L.length :=
        List.length_filter_eq_length_iff.mpr fun a ha => by simpa using hall a ha
      omega
    · obtain ⟨x, hx⟩ := Classical.not_forall.mp hall
      obtain ⟨hxL, hx⟩ := Classical.not_imp.mp hx
      have hxp := hper x hxL
      have hmem : ∀ t, iter r t x ∈ L := by
        intro t
        induction t with
        | zero => exact hxL
        | succ t ih => exact hr _ ih
      -- the orbit of `x` has `p` different members
      have hinj : ∀ i j, i < j → j < p → iter r i x ≠ iter r j x := by
        intro i j hij hj h
        have h1 : iter r (j - i) x = x := by
          have h2 := congrArg (iter r (p - i)) h
          rw [← iter_add, ← iter_add, show p - i + i = p by omega, hxp,
            show p - i + j = (j - i) + p by omega, iter_add, hxp] at h2
          exact h2.symm
        have h3 := iter_gcd r x _ _ h1 hxp
        rw [hp.gcd_eq_one (by omega) (by omega)] at h3
        exact hx h3
      let O := (List.range p).map fun t => iter r t x
      have hO : O.Nodup := by
        show List.Pairwise _ _
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := p))
        intro i j _ hj hij
        exact hinj i j hij (List.mem_range.mp hj)
      have hOmem : ∀ t, iter r t x ∈ O := by
        intro t
        refine List.mem_map.mpr ⟨t % p, List.mem_range.mpr (Nat.mod_lt _ (by omega)), iter_mod hxp t⟩
      have hOfix : ∀ y ∈ O, r y ≠ y := by
        intro y hy h
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
        have ht := List.mem_range.mp ht
        by_cases h1 : t + 1 = p
        · have h2 : iter r (t + 1) x = iter r t x := h
          rw [h1, hxp] at h2
          exact hinj 0 t (by omega) ht h2
        · exact hinj t (t + 1) (by omega) (by omega) h.symm
      let R := L.filter fun y => y ∉ O
      have hperm : L.Perm (O ++ R) := by
        rw [List.perm_ext_iff_of_nodup hL]
        · intro y
          simp only [List.mem_append, R, List.mem_filter, decide_eq_true_eq]
          constructor
          · intro hy
            by_cases h : y ∈ O
            · exact .inl h
            · exact .inr ⟨hy, h⟩
          · rintro (h | h)
            · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
              exact hmem t
            · exact h.1
        · rw [List.nodup_append]
          refine ⟨hO, hL.filter _, ?_⟩
          intro a ha b hb hab
          subst hab
          simp [R] at hb
          exact hb.2 ha
      have hlen : L.length = p + R.length := by
        rw [hperm.length_eq, List.length_append]; simp [O]
      have hfix : (L.filter fun x => r x = x).length = (R.filter fun x => r x = x).length := by
        rw [(hperm.filter _).length_eq, List.filter_append, List.length_append]
        have : (O.filter fun x => r x = x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simpa using hOfix y hy
        rw [this]; simp
      obtain ⟨q, hq⟩ := ih R (by omega) (hL.filter _)
        (by
          intro y hy
          simp only [R, List.mem_filter, decide_eq_true_eq] at hy ⊢
          refine ⟨hr y hy.1, fun h => hy.2 ?_⟩
          obtain ⟨t, _, ht⟩ := List.mem_map.mp h
          have ht : iter r t x = r y := ht
          have h1 : iter r (p - 1) (r y) = y := by
            have h2 := hper y hy.1
            rw [show p = (p - 1) + 1 by omega, iter_add] at h2
            exact h2
          rw [← h1, ← ht, ← iter_add]
          exact hOmem _)
        (fun y hy => hper y (List.mem_filter.mp hy).1)
      refine ⟨q + 1, ?_⟩
      rw [hlen, hfix, hq, Nat.mul_succ]
      omega

end Cloth
