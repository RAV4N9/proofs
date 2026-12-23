/-!
# New neighbours for every course

n people have a dinner of several courses at a round table with n chairs. Nobody may ever have the same neighbour twice. How few people have
to get up between two courses, and how many courses can there be?

The chairs are 0, 1, ..., n - 1 around the table, and after n - 1 comes 0 again. The people are 0, 1, ..., n - 1 too. A map `s` says who sits
where: on chair c sits the person `s c`. What `s` says about numbers from n on does not matter.
-/

namespace Dinner

/-- Everybody has a chair: on each chair sits somebody of the n people, and nobody sits on two chairs. -/
structure Seating (n : Nat) (s : Nat → Nat) : Prop where
  person : ∀ c < n, s c < n
  one : ∀ c < n, ∀ c' < n, s c = s c' → c = c'

/-- The people p and q sit side by side, on the chairs c and c + 1 (after the last chair comes chair 0), in this order or the other. -/
def Neighbours (n : Nat) (s : Nat → Nat) (p q : Nat) : Prop :=
  ∃ c < n, (s c = p ∧ s ((c + 1) % n) = q) ∨ (s c = q ∧ s ((c + 1) % n) = p)

/-- A dinner of k courses: in course t, for t = 0, ..., k - 1, the person `d t c` sits on chair c, and no two people are neighbours in two
different courses. -/
structure Dinner (n k : Nat) (d : Nat → Nat → Nat) : Prop where
  seating : ∀ t < k, Seating n (d t)
  new : ∀ t u, t < u → u < k → ∀ p q, Neighbours n (d t) p q → ¬ Neighbours n (d u) p q

/-- How many people get up between the seatings `s` and `s'`. We count the chairs that change their person. This is the same number: the
people who get up are those who sat on these chairs before, one on each. (`gotUp_people` in `Basics.lean` proves it.) -/
def gotUp (n : Nat) (s s' : Nat → Nat) : Nat := (List.range n).countP fun c => s c ≠ s' c

/-- There can be a second course for which exactly g people get up. -/
def SecondCourse (n g : Nat) : Prop := ∃ d, Dinner n 2 d ∧ gotUp n (d 0) (d 1) = g

/-- g is the least number of people who must get up for a second course, and there can be one. -/
def Least (n g : Nat) : Prop := SecondCourse n g ∧ ∀ g', SecondCourse n g' → g ≤ g'

/-- The free chairs of the host rule, for even n and the host on chair h: number i of them, for i = 0, ..., n / 2. They are
h, h + 2, h + 4, ..., h + n - 2 and then h + n - 1, the other neighbour of the host. -/
def freeChair (n h i : Nat) : Nat := (h + min (2 * i) (n - 1)) % n

/-- The host rule, for even n and the host on chair h: everybody on a free chair goes back by two in the list of the n / 2 + 1 free chairs (from
number i + 2 to number i, and from the first two to the last two), and all others keep their chairs. -/
structure BackByTwo (n h : Nat) (s s' : Nat → Nat) : Prop where
  back : ∀ i < n / 2 + 1, s' (freeChair n h i) = s (freeChair n h ((i + 2) % (n / 2 + 1)))
  keep : ∀ c < n, (∀ i < n / 2 + 1, c ≠ freeChair n h i) → s' c = s c

end Dinner
