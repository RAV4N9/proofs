# New neighbours for every course: proofs in Lean

n people have a dinner of several courses at a round table. Between two courses some of them get up and change chairs, and nobody may ever have the same neighbour twice. How few people have to get up, and how long can the dinner be? `proof.md`, one folder up, has the question and the proof on paper.

Core Lean 4.37.1 only; there is no Mathlib and nothing to download but Lean itself.

    lake build        # checks every proof, runs the tests and prints the axioms

A proof that Lean accepts still has to say the right thing. So read `Dinner/Defs.lean`, then `Dinner/Statements.lean` and the last three theorems of `Dinner/ThirtyOne.lean`; the rest is proof and can be skipped.

| Theorem | In a sentence |
| --- | --- |
| `at_least_half` | If nobody keeps a neighbour, at least half of the people get up. (Theorem 1) |
| `half_bound` | If n is even and never more than half of the people get up, there are at most n/4 courses, rounded down. (Theorem 2) |
| `half_reached` | For even n so many courses are possible: the people on the odd chairs stay, all others go four chairs on, and each time exactly half get up. (Theorem 2) |
| `longest` | A dinner of k courses needs at least 2k + 1 people, whoever gets up. (Theorem 3) |
| `host_even` | For even n there is a dinner of (n - 2)/2 courses in which exactly n/2 + 1 people get up each time, and each time by the spoken rule: everybody on a free chair goes back by two free chairs. (Theorem 3) |
| `host_odd` | For odd n there is a dinner of (n - 1)/2 courses in which exactly (n + 3)/2 people get up each time. (Theorem 3) |
| `second_course` | 3 and 4 people have no second course; 5 and 6 people need four on their feet for it; from 7 people on the least number is half of them, rounded up. (Theorem 4) |
| `thirty_one` | 31 people have a dinner of 15 courses in which exactly 16 of them get up each time. (Theorem 5) |
| `thirty_one_longest`, `thirty_one_fewest` | No dinner of 31 people is longer, and never can fewer than 16 get up. |

**The words in Lean.** The chairs are the numbers 0 to n - 1 around the table, and so are the people. A seating is a function `s`: on chair c sits the person `s c`. `Seating n s` says that these are people of the n, and that nobody sits on two chairs. `Neighbours n s p q` means that p and q sit on the chairs c and c + 1 for some c, in one order or the other, where chair 0 comes after the last. A dinner is a function `d` with the seating `d t` for the courses t = 0, ..., k - 1. `Dinner n k d` says that each of them is a seating, and that no two people are neighbours in two different courses.

`gotUp n s s'` is the number of people who get up between two seatings. It counts the chairs that change their person; `gotUp_people` in `Basics.lean` proves that this is the number of people who lose their chair. `SecondCourse n g` means that there is a dinner of two courses with exactly g people getting up between them, and `Least n g` that g is the least such number.

`freeChair n h i` is the free chair number i of the host rule if the host sits on chair h: h, h + 2, ..., h + n - 2 and then h + n - 1. `BackByTwo n h s s'` says that everybody on these chairs goes back by two in this list, from the first two to the last two, and that all others stay. In `host_even` the person n - 1 is the host in all courses.

Division is rounded down, so `n / 4` is floor(n/4) and `(n + 1) / 2` is half of n, rounded up. `half_reached`, `host_even` and `host_odd` have no lower bound for n, because none is needed: for very small n they speak of a dinner with one course or none, and say nothing about getting up.

**What is not proved here.** The spoken rule for odd n (first the last two swap, then everybody goes back by two) is not stated; `host_odd` has only the length of the dinner and the number of people who get up. The remark why one more person changes so much, the short proof for seven people, the open question for odd n, the dinners for 35 and 39 people, and what the program in `programs` found are not part of this either.

**Axioms.** Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no others; `Axioms.lean` prints them at each build. There is no `sorry` and no `native_decide`.

**Where things are.** `Basics.lean` has chairs around the table, counting, and the bound on the length of a dinner. `Half.lean` has Theorems 1 and 2, `Host.lean` the seatings of Theorem 3, and `Proofs.lean` the second course. `Statements.lean` has only the statements. `ThirtyOne.lean` has the dinner for 31 people, with a table that says in which course two people meet; so nobody can meet twice. `Tests.lean` checks the definitions on examples: seatings, neighbours, tables that are a dinner and tables that are not, and the rules for seven, eight and nine people.

**Where the proof differs from the paper.**

- *Changed chairs alternate.* The paper cuts the table into pairs of chairs in two ways. Lean counts all n pairs of neighbouring chairs at once: each has at least one changed chair, and there are only n changed chairs if each is counted twice, so no pair has two.
- *Four chairs on.* The paper lists the neighbours of one person in all courses. Lean looks at two neighbours a (odd) and b (even) in course t: b + 4t is a - 1 or a + 1, around the table. For two different courses this cannot be the same pair.
- *Who gets up in the host rule.* The paper follows each person to the next chair. Lean looks at each chair and compares who sits there before and after; the chairs that keep their person are 1, 3, ..., counted from the host, and the others are counted.
- *Seven people or more, odd.* The paper writes down how far apart the new neighbours were. Lean goes through the kinds of chairs and checks that no new neighbours are old ones.
