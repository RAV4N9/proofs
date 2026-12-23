// longest.cpp N G: how many courses can a dinner of N people have if at most G of them get up each time?
// It works from the rules alone and tries every way to change chairs. Built with: g++ -O3 -o longest longest.cpp
// Written apart from dinner.py, as a second check. The first course is 0, 1, ..., N-1. For the first change it tries one
// set of chairs of each kind that turning the table makes equal.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
int n, most, best = 1, longest;
bool met[32][32];
long long tried = 0;
typedef vector<int> Seating;

void note(const Seating &s, bool value) {
  for (int c = 0; c < n; c++) met[s[c]][s[(c + 1) % n]] = met[s[(c + 1) % n]][s[c]] = value;
}
int turned(int set) {  // the least of all turned copies of a set of chairs
  int least = set;
  for (int i = 1; i < n; i++) { set = (set >> 1) | ((set & 1) << (n - 1)); least = min(least, set); }
  return least;
}
void serve(const Seating &s, int courses);

struct Change {  // puts the people who got up on the free chairs, one after the other
  const Seating &old;
  int courses;
  Seating now;
  vector<int> chairs;
  int used = 0;
  void place(size_t i) {
    if (best >= longest) return;
    if (i == chairs.size()) {
      tried++;
      note(now, true);
      serve(now, courses + 1);
      note(now, false);
      return;
    }
    int c = chairs[i], left = now[(c + n - 1) % n], right = now[(c + 1) % n];
    for (size_t j = 0; j < chairs.size(); j++) {
      int who = old[chairs[j]];
      if (used >> j & 1 || j == i) continue;
      if ((left >= 0 && met[left][who]) || (right >= 0 && met[right][who])) continue;
      used ^= 1 << j; now[c] = who;
      place(i + 1);
      used ^= 1 << j; now[c] = -1;
    }
  }
};

void serve(const Seating &s, int courses) {
  best = max(best, courses);
  if (best >= longest || courses >= longest) return;
  for (int set = 0; set < 1 << n; set++) {
    if (__builtin_popcount(set) > most) continue;
    int stay = ~set & ((1 << n) - 1);
    if (stay & ((stay >> 1) | ((stay & 1) << (n - 1)))) continue;  // two neighbours would both stay
    if (courses == 1 && turned(set) != set) continue;
    Change change{s, courses, s, {}};
    for (int c = 0; c < n; c++) if (set >> c & 1) { change.chairs.push_back(c); change.now[c] = -1; }
    change.place(0);
  }
}

int main(int argc, char **argv) {
  if (argc != 3 || (n = atoi(argv[1])) < 3 || n > 25) return fprintf(stderr, "longest N G, with N from 3 to 25\n"), 2;
  most = atoi(argv[2]);
  longest = (n - 1) / 2;
  Seating first(n);
  iota(first.begin(), first.end(), 0);
  note(first, true);
  serve(first, 1);
  printf("%d people, at most %d get up: at most %d courses (%lld seatings tried)\n", n, most, best, tried);
}
