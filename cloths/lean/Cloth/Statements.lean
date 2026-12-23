import Cloth.Connected
import Cloth.Divides
import Cloth.Loop
import Cloth.Recurrence.Main
/-!
# Cloths that hang together: the theorems

All statements are about the definitions in `Cloth/Defs.lean`. The proofs are in the imported files.
-/

namespace Cloth

/-! ## What "hangs together" means -/

/-- A cloth hangs together exactly when one can go from every thread to every other by steps from a thread to one
that it lies over. -/
theorem hangsTogether_iff_connected {m n : Nat} (c : Cloth m n) :
    HangsTogether c ↔ ∀ a b, Reaches c a b :=
  hangsTogether_iff_stronglyConnected c

/-! ## Divisibility -/

/-- If `p` is prime and `p - 1` divides `m - 1`, then `p` divides the number of `m` by `n` cloths that hang
together, for every `n ≥ 1`. -/
theorem prime_divides (p m n : Nat) (hp : IsPrime p) (hpm : (p - 1) ∣ (m - 1)) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    p ∣ s m n :=
  prime_dvd_s p m n hp hpm hm hn

/-- All these primes at once: their product `D m` divides `s m n`. -/
theorem D_divides (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) : D m ∣ s m n :=
  D_dvd_s m n hm hn

/-! ## The recurrence -/

theorem sumUpTo_eq (m : Nat) (f : Nat → Int) : sumUpTo m f = Rec.sumTo (m + 1) f := by
  have : ∀ k, ((List.range k).map f).sum = Rec.sumTo k f := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.range_succ, Rec.sumTo, ih]
  exact this _

/-- **The recurrence.** For `(m, n) ≠ (0, 0)` the sum over `0 ≤ i ≤ m` and `0 ≤ j ≤ n` of
`C(m,i) C(n,j) signed(i,j) 2^((m-i)(n-j))` is 0. -/
theorem recurrence (m n : Nat) (h : 0 < m + n) :
    sumUpTo m (fun i => sumUpTo n (fun j =>
      (choose m i : Int) * (choose n j : Int) * signed i j * 2 ^ ((m - i) * (n - j)))) = 0 := by
  simp only [sumUpTo_eq]
  exact Rec.recurrence m n h

/-- **The recurrence fixes `s`.** Any table `d` with the same border that satisfies it for `m, n ≥ 1` is `- s`
inside. -/
theorem recurrence_determines (d : Nat → Nat → Int)
    (h0 : ∀ i, d i 0 = (-1) ^ i) (h1 : ∀ j, d 0 j = (-1) ^ j)
    (hr : ∀ m n, 1 ≤ m → 1 ≤ n → sumUpTo m (fun i => sumUpTo n (fun j =>
      (choose m i : Int) * (choose n j : Int) * d i j * 2 ^ ((m - i) * (n - j)))) = 0)
    (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) : (s m n : Int) = - d m n := by
  simp only [sumUpTo_eq] at hr
  exact Rec.recurrence_unique d h0 h1 hr m n hm hn

/-! Values that follow from the recurrence. No cloth is listed here; `Tests.lean` lists them. -/

theorem value (m n v : Nat) (hm : 0 < m) (hn : 0 < n) (h : Rec.solve (m+n+1) m n = -(v : Int)) : s m n = v := by
  have := Rec.s_computed m n hm hn
  omega

theorem s_2_2 : s 2 2 = 2 := value _ _ _ (by decide) (by decide) (by decide +kernel)
theorem s_2_3 : s 2 3 = 6 := value _ _ _ (by decide) (by decide) (by decide +kernel)
theorem s_3_3 : s 3 3 = 102 := value _ _ _ (by decide) (by decide) (by decide +kernel)
theorem s_3_4 : s 3 4 = 906 := value _ _ _ (by decide) (by decide) (by decide +kernel)
theorem s_4_4 : s 4 4 = 22730 := value _ _ _ (by decide) (by decide) (by decide +kernel)
theorem s_5_5 : s 5 5 = 17564070 := value _ _ _ (by decide) (by decide) (by decide +kernel)

/-! ## Load-bearing crossings: those whose flip makes the cloth fall apart -/

/-- In a cloth that hangs together, with at least three threads each way, the load-bearing crossings close no loop. -/
theorem loadBearing_no_loop {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (c : Cloth m n) (hc : HangsTogether c) :
    ¬ ∃ k v, LoadBearingLoop c k v :=
  Bearing.load_bearing_no_loop hm hn c hc

/-- So there are at most `m + n - 1` of them: every list `J` of different load-bearing crossings is that short. -/
theorem loadBearing_count {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) (c : Cloth m n) (hc : HangsTogether c)
    (J : List (Fin m × Fin n)) (hJ : J.Nodup) (hb : ∀ p ∈ J, LoadBearing c p.1 p.2) : J.length + 1 ≤ m + n :=
  Bearing.load_bearing_count hm hn c hc J hJ hb

/-- The bound is reached: some cloth that hangs together has `m + n - 1` load-bearing crossings. -/
theorem loadBearing_bound_reached {m n : Nat} (hm : 2 ≤ m) (hn : 2 ≤ n) : ∃ c : Cloth m n, HangsTogether c ∧
    ∃ J : List (Fin m × Fin n), J.Nodup ∧ J.length + 1 = m + n ∧ ∀ p ∈ J, LoadBearing c p.1 p.2 :=
  Bearing.bound_reached hm hn

/-- With two warps every crossing of a cloth that hangs together is load-bearing. -/
theorem loadBearing_two_warps {n : Nat} (c : Cloth 2 n) (hc : HangsTogether c) (i : Fin 2) (j : Fin n) :
    LoadBearing c i j :=
  Bearing.two_warps c hc i j

end Cloth
