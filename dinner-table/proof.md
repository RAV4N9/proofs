# New neighbours for every course

## The rules

n people sit at a round table, one on each of n chairs, and have a dinner of several courses. Between two courses
some people get up. Each of them then sits down on a chair that has become free, a different one from before. All
others keep their chairs. The rule of the evening: **nobody may ever have the same neighbour twice**, in the whole
dinner.

We number the chairs 0, 1, ..., n - 1 around the table; after n - 1 comes 0 again, so chair -2 is chair n - 2. "On"
means towards higher numbers, "back" towards lower ones. We always take n >= 3, so everybody has two neighbours.

How few people have to get up, and how many courses can the dinner have?

## The results

**Theorem 1 (at least half).** Between two courses at least half of the people must get up: at least n/2 if n is
even, at least (n + 1)/2 if n is odd.

**Theorem 2 (only half get up).** Let n be even, and let only n/2 people get up each time. Then the dinner has at
most floor(n/4) courses (that is n/4, rounded down). So many are possible, by an easy rule: every second person,
always the same ones, moves four chairs on. (For n = 4 and 6 this means that there is no second course.)

**Theorem 3 (one more).** The longest dinner possible has (n - 1)/2 courses if n is odd, and (n - 2)/2 if n is even,
whoever gets up. It can be done with few people on their feet:

- if n is even, n/2 + 1 people get up each time,
- if n is odd, (n + 3)/2 people get up each time.

(For n = 3 and 4 there is only one course, so nobody gets up.) So for a large even table one more person makes the
dinner about twice as long:

    people                              6   8  10  12  14  16  18  20
    courses if n/2 get up               1   2   2   3   3   4   4   5
    courses if n/2 + 1 get up           2   3   4   5   6   7   8   9   (no dinner is longer)

**Theorem 4 (a second course).** For n = 3 and 4 there is no second course. For n = 5 and n = 6 four people must get
up for it, and four are enough. For every n >= 7 half of the people, rounded up, are enough.

**Theorem 5 (thirty-one people).** With 31 people there is a dinner of 15 courses, the longest possible, in which
only 16 = (n + 1)/2 people get up each time.

**Seventeen people, and none before (by computer).** With (n + 1)/2 people on their feet the dinner has at most 1, 2, 3,
4, 5 and 6 courses for n = 5, 7, 9, 11, 13 and 15, always one less than the longest. For n = 17 nothing is missing: there
is a dinner of eight courses in which nine people get up each time. The same holds for n = 31, 35 and 39.

**Open.** Is it possible for every odd n from 17 on? We don't know it for 19, 21, 23, 25, 27 and 29, nor if it happens for
all large odd n.

## Proof of Theorem 1

Take two neighbouring chairs. If both people on them stayed, they would be neighbours again. So of any two
neighbouring chairs at least one changes its person. Going once around the table there are n pairs of neighbouring
chairs, and each chair is in two of them. So at least n/2 chairs change their person, and as many people get up. For
odd n this number is at least (n + 1)/2, because it is a whole number. QED (This means: end of the proof.)

## Proof of Theorem 2

**Not more than floor(n/4).** Let n be even and let n/2 people get up. The pairs of chairs (0,1), (2,3), ...,
(n-2,n-1) are n/2 pairs without a common chair. In each pair at least one chair changes its person, and only n/2
chairs change. So in each pair exactly one does. The same holds for the pairs (1,2), (3,4), ..., (n-1,0). So around
the table changed and unchanged chairs alternate: the changed chairs are all the even ones, or all the odd ones.

So those who get up all come from even chairs and sit down on even chairs, or all from odd chairs to odd chairs.
**In the whole dinner nobody ever changes between even and odd.** The table falls into two camps of n/2 people, and
all neighbours of a person are from the other camp. In each course a person has two new neighbours there. So with k
courses 2k <= n/2, and k <= floor(n/4). (It does not matter if sometimes the even chairs change and sometimes the
odd ones.)

**The rule.** In the first course person x sits on chair x. The people on the odd chairs never move. The others move
four chairs on each time. So in course t (t = 0 is the first) the person x, x even, sits on chair x + 4t, between
the people x + 4t - 1 and x + 4t + 1. For t = 0, 1, ..., K - 1 with K = floor(n/4) these neighbours are x - 1,
x + 1, x + 3, x + 5, ..., x + 4K - 3. The first and the last are 4K - 2 < n apart, so they are 2K different people.
So nobody on an even chair meets the same neighbour twice. Every pair of neighbours has one person from an even
chair and one from an odd chair, so for the people on the odd chairs this follows. And exactly n/2 people get up
each time (for n >= 8, when there is a second course, four chairs on is another chair). QED

## Proof of Theorem 3

**Not longer.** In k courses everybody has 2k different neighbours among the n - 1 others. So k <= (n - 1)/2, and
for even n this means k <= (n - 2)/2.

**The seatings.** The zigzag is an old idea of Walecki, published by Lucas (see the end). What we add is where to
put each seating on the chairs, so that few people move.

One person is the host. The other N = n - 1 people get the numbers 0, 1, ..., N - 1, and we calculate with these
numbers around the clock: after N - 1 comes 0 again. Let m = floor(n/2), so n = 2m or n = 2m + 1. In course k (k = 0
is the first) the host sits on chair -2k. Counted from the host, chair number

- 2j + 1 has the person k - j (for j = 0, 1, ..., m - 1),
- 2j has the person k + j (for j = 1, 2, ..., m - 1, and also for j = m if n is odd).

So from the host on we meet k, k + 1, k - 1, k + 2, k - 2, and so on. For even n these are the people from
k - (m - 1) to k + (m - 1), which are 2m - 1 = N in a row. For odd n they are those from k - (m - 1) to k + m, which
are 2m = N in a row. So everybody has exactly one chair.

**No neighbours twice.** Take the courses k = 0, 1, ..., K - 1, with K = m - 1 for even n and K = m for odd n.

- *Two neighbours without the host.* If they sit on the chairs 2j and 2j + 1, their numbers add up to
  (k + j) + (k - j) = 2k. On the chairs 2j + 1 and 2j + 2 they add up to (k - j) + (k + j + 1) = 2k + 1. (All sums
  around the clock, with N hours.) The sums 2k and 2k + 1 for k < K are the numbers 0, 1, ..., 2K - 1, and 2K <= N. So
  they are all different. The sum of two people's numbers never changes. If they were neighbours in two courses, the
  same sum would come twice.
- *The host.* The neighbours of the host are the person k, on the next chair, and the person on the last chair, n - 1.
  For n = 2m this is k - (m - 1), which is the same as k + m, because N = 2m - 1. For n = 2m + 1 it is k + m. For
  k < K <= m the numbers k are below m, and the numbers k + m lie between m and N - 1. So they are all different.

For odd n this makes (n - 1)/2 courses, for even n (n - 2)/2. In an even table everybody has then sat next to all
others but one; in an odd table next to all others.

**Few people move.** We count all chairs from the place of the host in course k. In course k + 1 the host sits on
chair -2, so the chair that is number c from there is number c - 2 from the old place. Take the person on chair
2j + 1 in course k, where j <= m - 2. This is person k - j = (k + 1) - (j + 1). In course k + 1 this person is on
the chair number 2(j + 1) + 1 = 2j + 3 from the new place of the host, and that is chair 2j + 1 from the old one.
**So this person stays.** These are the m - 1 people on the chairs 1, 3, ..., 2m - 3. So at most n - (m - 1) people
move, which is m + 1 = n/2 + 1 for even n, and m + 2 = (n + 3)/2 for odd n. The next part shows that all of them do.

**The rule to say aloud.** Where do the others go? A second course needs K >= 2, so let n >= 5. Chair 0 is always
the place where the host sits now; before each change we count afresh from there.

- The host goes from chair 0 to chair -2.
- The person k + 1 on chair 2 sits on chair 1 from the new place, which is chair -1.
- The person k + j on chair 2j, for j >= 2, is (k + 1) + (j - 1), so sits on chair 2j - 2 from the new place, which is
  chair 2j - 4.
- The person k - (m - 1) on chair 2m - 1 is (k + 1) - m. For even n this is (k + 1) + (m - 1), who sits on chair
  2m - 2 from the new place, so on chair 2m - 4. For odd n it is (k + 1) + m, on chair 2m from the new place, so on
  chair 2m - 2.

They move 2, 3, 4 and (from chair 2m - 1) 3 or 1 chairs back. As n >= 5, this is always another chair. So all of
them get up, and Theorem 3 is proved. QED

*Even n.* The people who get up are the host, every second person from the host on, and the neighbour behind the
host, on chair 2m - 1. (The neighbour on chair 1 stays.) In the order of the table their chairs are 0, 2, 4, ...,
2m - 2, 2m - 1. In this list of free chairs the host goes from the first to the last but one (chair -2 is 2m - 2),
chair 2 to the last (chair -1 is 2m - 1), chair 4 to chair 0, and so on, and chair 2m - 1 to 2m - 4. So **all who
got up go back by two free chairs**: pass one, take the next. (Before the first in the list comes the last again.)

*Odd n.* Here the host, every second person from the host on, and also the person on chair 2m - 1 get up. The chairs
are 0, 2, 4, ..., 2m - 2, 2m - 1, 2m. First the two people from the last two, 2m - 1 and 2m, swap (in thought is
enough). Then all who got up go back by two free chairs. (Chair 2m - 1 to 2m - 2, and chair 2m to 2m - 4.)

**Why one more person changes so much.** In Theorem 2 the table falls into two camps, and nobody ever meets anybody
of their own. In the rule for even n each time one person (on chair 2) goes from the even chairs to the odd ones,
and one (on chair 2m - 1) the other way. So the camps mix.

## Seven people: why it stops at two

For seven people the longest dinner has three courses (Theorem 3), but not if four people get up. For this there is a
short reason:

**If only four of seven people get up between two courses, there is no third course,** neither before nor after these
two, whoever gets up for it.

Proof. Three people keep their chairs. No two of them sit side by side, because they would be neighbours again. So in
both courses all their neighbours are among the four who get up. Each of the three has two neighbours in each course,
all different, so after the two courses each of them has sat next to all four. In any other course each of the three
could sit only next to the other two. Then these three would be a closed ring of their own, but a course is one ring of
seven. QED

So in a dinner of three courses at least five people get up each time, and by Theorem 3 five are enough. The program
`programs/seven.py` finds the same by trying all seatings. This proof is only on paper, not in Lean. It does not work
for 9 people or more: there those who stay have still not met some of the others after two courses. For 9, 11 and 13 we
only know the computer's answer.

## Proof of Theorem 4

For n = 3 all are neighbours of all, and for n = 4 everybody has only one person who is not yet a neighbour. So
there is no second course.

In the first course person x sits on chair x.

n = 5: by Theorem 3 four people are enough. Three are not: two people would stay, not on neighbouring chairs. On
five chairs there is then exactly one chair between them on one side, so we may number the chairs so that they are 0
and 2. The new person on chair 1 must not have been a neighbour of person 0, who had 4 and 1, nor of person 2, who
had 1 and 3. So only 0 and 2 are left, but these two keep their own chairs. Fewer than three are not enough by
Theorem 1.

n = 6: by Theorem 3 four are enough. By Theorem 2 three are not, because floor(6/4) = 1, and fewer are not by
Theorem 1.

n >= 8, even: Theorem 2, because floor(n/4) >= 2.

n >= 7, odd: let n = 2m + 1, m >= 3. The people on the m + 1 chairs 0, 2, 4, ..., 2m - 2, 2m - 1 get up, and
everybody goes back by two free chairs in this list. So

- chair 2j gets the person 2j + 4, for j = 0, ..., m - 3,
- chair 2m - 4 gets the person 2m - 1,
- chair 2m - 2 gets the person 0, and chair 2m - 1 gets the person 2.

The others, on the chairs 1, 3, ..., 2m - 3 and 2m, stay. We write down how many steps apart the new neighbours were
in the first course, going on around the table from one of the two to the other, over the end if needed. For old
neighbours this number is 1 or n - 1, whichever of the two we start from.

- Chair 2j with j <= m - 3: the person 2j + 4 is next to 2j + 1 (3 apart) and next to 2j - 1 (5 apart; for j = 0 this
  is the person on chair 2m, which is chair -1).
- Chair 2m - 4: the person 2m - 1 is next to 2m - 5 (4 apart) and next to 2m - 3 (2 apart).
- Chair 2m - 2: the person 0 is next to 2m - 3 (4 apart, over the end) and next to the person 2 on chair 2m - 1 (2
  apart).
- Chair 2m - 1: the person 2 is next to the person 2m, who is -1 (3 apart).

The numbers are 2, 3, 4 and 5, and none of them is 1 or n - 1, because n - 1 >= 6. So nobody has an old neighbour.
And m + 1 = (n + 1)/2 people got up. QED

## Proof of Theorem 5

The people are 15 red ones, r0 to r14, 15 blue ones, b0 to b14, and a guest X. In the first course they sit on the
chairs 0, 1, ..., 30 in this order:

    b7  r3  r0  r5  b0  b8  r9  r11 b12 r1  b4
    r13 r4  b13 r6  r7  b9  b10 r12 b2  r2  r10
    r14 X   b14 b1  r8  b5  b11 b6  b3

The change is the same each time. Whoever sits on a chair, the next one of the same colour sits 20 chairs further
back in the next course (after r14 comes r0, after b14 comes b0, and after X comes X). So on chair c of course t (t =
0 is the first) sits the person from chair c + 20t of the first course, with t added to the number.

**No neighbours twice.** Give each pair of people a type: two of the same colour have as type the colour and the
distance of their numbers around the clock with 15 hours (1 to 7); a red and a blue one have the blue number minus
the red one (0 to 14, also around the clock); X and another one have the colour of the other one. These are 7 + 7 +
15 + 2 = 31 types. Each type has 15 pairs, and adding 1 to all numbers goes through these 15 pairs one after the
other (15 is odd, so no pair of one colour comes back earlier with its two people swapped). In the first course the
31 pairs of neighbours have 31 different types; one can read this off the list. In each later course each pair of
neighbours is a pair of the course before, with 1 added. So in 15 courses no pair comes twice, and all 31 * 15 = 465
pairs come once.

**Only 16 get up.** The person on chair c stays if the first list has on chair c + 20 the one before the person on
chair c. This is so for the 15 chairs c = 2, 4, 6, ..., 30: for example r0 on chair 2 and r14 on chair 22, or b0 on
chair 4 and b14 on chair 24. As the change is always the same, only turned, each time 15 people stay. (In course t
these are the chairs 2 - 20t, 4 - 20t, and so on.) The other 16 get up, and fewer are not possible by Theorem 1. QED

**How it was found.** By a program that looks only for dinners of this kind: two colours with (n - 1)/2 people each,
a guest, and the same change each time. This needs (n - 1)/2 odd. For n = 7, 11, 15, 19, 23 and 27 it went through
all possibilities and there is none of this kind. For n = 31, 35 and 39 there are some. The dinner
for 17 is of no such kind.

## Seventeen people, and none before

**What such a change looks like.** Let n = 2m + 1, and let only m + 1 people get up. Then m people stay, and no two of
them sit side by side (Theorem 1). So they leave m gaps between them, with m + 1 chairs in all: one gap has two chairs,
and all others have one. This leaves few ways to try, and a computer can go through all of them.

**5 to 15 people: no.** `programs/gaps.cpp` tries every dinner with such changes, and `programs/cross.cpp` does it again in
another way. They were written separately and count the same dinners. With the first course and the first gap fixed, 15
people have

    courses      2        3            4            5          6      7
    dinners   1679  2986208    171428368    125777038    230148      0

so there is none with seven courses, the longest possible. It takes about a minute. For up to 13 people
`programs/dinner.py` and `programs/longest.cpp` had found the same from the rules alone.

**17 people: yes.** Here is who sits on the chairs 0 to 16 in each course:

    13  1 11 16 10  9 12  2  4  3 15  5  6  0  7 14  8
    12  1 14 16 15  9 13  2  0  3  5 10  6 11  7  4  8
     3  9 14 10 15 11 13 12  0  4  5 16  6  1  7  2  8
     0  9  1 10  2 11  3 12  4 13  5 14  6 15  7 16  8
     0 15  1 16  2 14  3 10  4  9  5  8  6 13  7 12 11
     4 15 12 16  0 14 13 10  8  1  5  2  6  3  7  9 11
     8 15 13 16  4 14 12 10  0  1  3  2  9  6  7  5 11
    14 15  2  1  4  6 12  5  0 13  3 16  9  8  7 10 11

Each line has every person once, any two neighbouring lines differ on nine chairs, and all 17 * 8 = 136 pairs of
neighbours are different, so everybody has met everybody. `programs/table17.py` checks this. A program found it on 24
December 2026. It started from the course in the middle and let chains of courses grow from there in both directions.

## What was checked, and what was known

The program `programs/dinner.py` works from the rules alone. It tries all ways to get up and sit down again for
small tables: for the second course up to 12 people, and for the longest dinner up to 10 people with half of them
(rounded up) or one more on their feet, and 11 people with 6. It also plays the rules above for up to 60 people.
Theorems 1 to 5 are also proved in Lean, in the folder `lean`, with the rule to say aloud for even n; the rule for odd
n (with the swap) is proved only here. `programs/table31.py` plays the dinners for 31, 35 and 39 people and checks them from the rules
alone, `programs/search31.cpp` found them, and `programs/longest.cpp` tried everything for 13 people.

Known before: the longest dinner. É. Lucas asks for it with children who dance in a ring and hold hands, and nobody
may have the same neighbour twice (Récréations mathématiques, volume 2, second edition 1896, "Les rondes
enfantines", from page 162). He gives the zigzag of Walecki, a teacher in Paris, for odd numbers, and a similar one
for even numbers, where everybody misses one other. He also has rings in which boys and girls take turns ("Les
rondes alternées", pages 168 to 170). There the boys stay in place and the girls move on by four chairs: this is our
rule of Theorem 2, for tables with 4, 8, 12, ... people, and he proves the count n/4 for such rings. He does not ask
whether fewer could move. New in our Theorem 2 is only that with half of the people on their feet it must be like this.

Known before, too: why at least half must get up. E. Duchêne, H. Kheddouci, R. J. Nowakowski and M. A. Tahraoui
(Labeled packings of graphs, Australasian Journal of Combinatorics 57, 2013) ask how many people can keep their chairs
for the whole dinner. Their Lemma 6 is the reason in our Theorem 1, and their seatings for two courses cover most of
our Theorem 4. In a longest dinner at an odd table at most one person can keep the chair all evening, so their numbers
say nothing about Theorems 3 and 5.

The question how few people have to move each time is in a blog post of 12 March 2020 (ongspxm, "tickler - seating
arrangement"), which leaves it open. We did not find an answer in papers, the OEIS or puzzle pages, but we have not
seen all of the older papers.
