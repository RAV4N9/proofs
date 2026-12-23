// Second method: no triangles, no angles, no decimals. Only walks on the map.
//
// The map is the "unrolled" version of a small graph: a place on the map is (corner of the small graph,
// how often each small edge was crossed, forwards minus backwards). Flipping a shape with n sides is a walk
// on the map of the graph with 2 corners and n edges between them; rolling a tetrahedron over its edges is a
// walk on the map of the graph with 4 corners, all joined (K4).
//
// A walk brings every shape home exactly when it crosses every single edge of the map equally often both ways.
// This program looks for all walks of a given length that do so and never step straight back.
//
// Build: g++ -O2 -o map_walks map_walks.cpp    Run: ./map_walks 3 22   (sides, longest length)   ./map_walks K4 30
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <array>
#include <vector>
#include <string>
using namespace std;
typedef array<signed char, 8> Key;                 // the counts of the small edges, then the edge's own number
struct E { int a, b; };
static vector<E> edges; static int corners, L;
static map<Key, int> net;                          // edge of the map -> crossings one way minus the other
static Key pos; static long long found; static int unpaid; static vector<int> word, first;
static void step(int at, int came, int left) {
  if (unpaid > left) return;                       // each step can settle at most one crossing
  if (left == 0) { if (!found) first = word; found++; return; }
  for (int e = 0; e < (int)edges.size(); e++) {
    if (e == came) continue;                       // never undo the move just made
    int dir; if (edges[e].a == at) dir = 1; else if (edges[e].b == at) dir = -1; else continue;
    if (dir < 0) pos[e]--;                         // name the edge by its place on the "a" side
    Key k = pos; k[7] = (signed char)e; if (dir > 0) pos[e]++;
    int &n = net[k]; int before = abs(n); n += dir; unpaid += abs(n) - before; bool zero = n == 0;
    word.push_back(e);
    step(dir > 0 ? edges[e].b : edges[e].a, e, left - 1);
    word.pop_back();
    int &m = net[k]; before = abs(m); m -= dir; unpaid += abs(m) - before; if (m == 0) net.erase(k); (void)zero;
    pos[e] -= dir;
  }
}
int main(int argc, char **argv) {
  if (argc < 3) return 2;
  if (!strcmp(argv[1], "K4")) { corners = 4; for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) edges.push_back({i, j}); }
  else { corners = 2; for (int i = 0; i < atoi(argv[1]); i++) edges.push_back({0, 1}); }
  for (L = 1; L <= atoi(argv[2]); L++) {
    found = 0; net.clear(); pos.fill(0); unpaid = 0; word.clear();
    step(0, -1, L);
    if (found) { printf("length %d: %lld walks, first:", L, found); for (int e : first) printf(" %d", e); printf("\n"); fflush(stdout); }
    else { printf("length %d: none\n", L); fflush(stdout); }
  }
}
