# The dinner table

Friends sit at a round table and have a dinner of several courses. Between two courses some of them get up and change chairs. **Nobody may ever have the same neighbour twice.** How few people have to get up, and how long can the dinner last?

- **At least half must get up each time.** If two neighbours both stayed, they would be neighbours again.
- **With exactly half, at an even table, it is a short dinner:** n/4 courses at most, rounded down. Every second person moves four chairs on, always the same ones.
- **One more person makes it about twice as long.** Then the dinner lasts as long as any dinner can: (n − 2)/2 courses. Twelve people with six on their feet get three courses, with seven they get five.

## The pattern that breaks at 31

At an odd table, can half of the people, rounded up, be enough for the longest dinner? A computer tried everything for 5, 7, 9, 11 and 13 people. Each time the answer is no, and the dinner is one course short.

**With 31 people it is possible:** 15 courses, 16 people on their feet each time, and in the end everybody has sat next to everybody. We also found such dinners for 35 and 39 people.

**Open:** what is the smallest odd table, from five people on, where it works? It is one of 15, 17, 19, 21, 23, 25, 27, 29 and 31. If you find a dinner for one of these, please open an issue.

## What was known

The longest dinner, without counting who gets up, is old: Édouard Lucas asks for it in his *Récréations mathématiques*, with children who dance in a ring, and gives a zigzag by Walecki that solves it. We did not find the question of how few have to get up.

## What is checked

| | |
| --- | --- |
| At least half; the longest dinners with half and with one more; the second course; 31 people | [Lean](lean/) and [paper](proof.md) |
| 35 and 39 people | program [table31.py](programs/table31.py) |
| 5 to 13 people fall one course short | every possibility tried by program |

[dinner.py](programs/dinner.py) and [longest.cpp](programs/longest.cpp) know only the rules of the dinner, not the proofs. [search31.cpp](programs/search31.cpp) found the dinner for 31.
