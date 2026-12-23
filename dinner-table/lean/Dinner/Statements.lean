import Dinner.Proofs
/-!
# The statements

On chair c of 0, ..., n - 1 sits the person `s c`, in course t of a dinner the person `d t c`. The words `Neighbours`, `Dinner`, `gotUp`,
`Least` and `BackByTwo` are in `Defs.lean`. The proofs are in the other files. All divisions are rounded down.
-/

namespace Dinner

/-! ## At least half -/

/-- If no neighbours in `s` are neighbours again in `s'`, at least half of the people get up. (Theorem 1) -/
theorem at_least_half (n : Nat) (s s' : Nat → Nat) (new : ∀ p q, Neighbours n s p q → ¬ Neighbours n s' p q) : n ≤ 2 * gotUp n s s' :=
  at_least_half_proof n s s' new

/-! ## Only half get up -/

/-- If n is even and never more than half of the people get up, there are at most n / 4 courses. (Theorem 2) -/
theorem half_bound (n k : Nat) (d : Nat → Nat → Nat) (hn : 3 ≤ n) (even : n % 2 = 0) (dinner : Dinner n k d)
    (half : ∀ t, t + 1 < k → 2 * gotUp n (d t) (d (t + 1)) ≤ n) : k ≤ n / 4 :=
  half_bound_proof n k d hn even dinner half

/-- For even n there is a dinner of n / 4 courses in which half of the people get up each time. In the first course person c sits on chair c;
then the people on the odd chairs always stay, and all others go four chairs on. (Theorem 2) -/
theorem half_reached (n : Nat) (even : n % 2 = 0) :
    ∃ d, Dinner n (n / 4) d ∧ (∀ c, d 0 c = c) ∧ ∀ t, t + 1 < n / 4 →
      gotUp n (d t) (d (t + 1)) = n / 2 ∧
      (∀ c < n, c % 2 = 1 → d (t + 1) c = d t c) ∧ (∀ c < n, c % 2 = 0 → d (t + 1) ((c + 4) % n) = d t c) :=
  half_reached_proof n even

/-! ## The longest dinner -/

/-- No dinner has more than (n - 1) / 2 courses, whoever gets up. (Theorem 3) -/
theorem longest (n k : Nat) (d : Nat → Nat → Nat) (hn : 3 ≤ n) (dinner : Dinner n k d) : 2 * k + 1 ≤ n :=
  longest_proof n k d hn dinner

/-- For even n there is a dinner of (n - 2) / 2 courses, the longest possible, in which n / 2 + 1 people get up each time. The rule to say
aloud: one person, here number n - 1, is the host all evening and sits on some chair h, and everybody on a free chair goes back by two free
chairs. (Theorem 3) -/
theorem host_even (n : Nat) (even : n % 2 = 0) :
    ∃ d, Dinner n ((n - 2) / 2) d ∧ ∀ t, t + 1 < (n - 2) / 2 →
      gotUp n (d t) (d (t + 1)) = n / 2 + 1 ∧ ∃ h < n, d t h = n - 1 ∧ BackByTwo n h (d t) (d (t + 1)) :=
  host_even_proof n even

/-- For odd n there is a dinner of (n - 1) / 2 courses, the longest possible, in which (n + 3) / 2 people get up each time. (Theorem 3) -/
theorem host_odd (n : Nat) (odd : n % 2 = 1) :
    ∃ d, Dinner n ((n - 1) / 2) d ∧ ∀ t, t + 1 < (n - 1) / 2 → gotUp n (d t) (d (t + 1)) = (n + 3) / 2 :=
  host_odd_proof n odd

/-! ## A second course -/

/-- For 3 and 4 people there is no second course. For 5 and for 6 people at least four must get up for it, and four are enough. From 7 people
on it is half of the people, rounded up. (Theorem 4) -/
theorem second_course : (∀ g, ¬ SecondCourse 3 g) ∧ (∀ g, ¬ SecondCourse 4 g) ∧ Least 5 4 ∧ Least 6 4 ∧
    ∀ n, 7 ≤ n → Least n ((n + 1) / 2) :=
  second_course_proof

end Dinner
