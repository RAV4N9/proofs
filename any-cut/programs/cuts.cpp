// Cuts along the lines of a fine grid on a solid, each opened by swinging one small cell after another
// flat over its hinge, in whole numbers. Nothing here knows about the print that a rolling solid leaves.
//   1. Does the opened paper lie on itself anywhere?
//   2. Walk around its rim. Can the rim be split into six parts A B C D E F, where D is A walked backwards
//      at another place, and B, C, E, F look the same after half a turn? (John Conway's test for a tile.)
//   3. Take the shifts and half turns that this split gives, and check on paper that wraps around
//      that every cell of the plane is covered exactly once.
//
//   c++ -O2 -std=c++20 cuts.cpp -o cuts
//   ./cuts                every cut on the small grids, and chance cuts on the finer ones
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef array<int, 3> Spot;                              // a point on the solid
typedef pair<int, int> At;                               // a point of the plane, on a grid with sides of length 1
struct Solid { string name; int sides; vector<vector<Spot>> cells; vector<vector<int>> edge; };     // edge: which line of the grid each side is
struct Hinge { int a, i, b, j; };                        // side i of cell a is side j of cell b

void nameSides(Solid& s, function<Spot(Spot)> same) {     // a side is known by its middle (times two)
  map<Spot, int> id;
  for (auto& c : s.cells) { s.edge.emplace_back(); for (size_t i = 0; i < c.size(); i++) { Spot p = c[i], q = c[(i + 1) % c.size()]; s.edge.back().push_back(id.try_emplace(same({p[0] + q[0], p[1] + q[1], p[2] + q[2]}), (int)id.size()).first->second); } }
}
Solid tetrahedron(int n) {                               // four equal triangles, each side divided into n
  const Spot c[4] = {{0, 0, 0}, {1, 1, 0}, {1, 0, 1}, {0, 1, 1}}; Solid s{"tetrahedron, sides in " + to_string(n), 3, {}, {}};
  for (auto f : {array{0, 1, 2}, array{0, 2, 3}, array{0, 3, 1}, array{1, 3, 2}}) {     // all seen the same way round
    auto at = [&](int i, int j) { Spot p; for (int k = 0; k < 3; k++) p[k] = c[f[0]][k] * (n - i - j) + c[f[1]][k] * i + c[f[2]][k] * j; return p; };
    for (int i = 0; i < n; i++) for (int j = 0; i + j < n; j++) {
      s.cells.push_back({at(i, j), at(i + 1, j), at(i, j + 1)});
      if (i + j < n - 1) s.cells.push_back({at(i + 1, j + 1), at(i, j + 1), at(i + 1, j)});
    }
  }
  nameSides(s, [](Spot p) { return p; }); return s;
}
Solid box(int a, int b, int c) {                         // a box of a by b by c squares; c = 0 is a sealed envelope
  const int side[3] = {a, b, c}; Solid s{(c ? "box " + to_string(a) + " by " + to_string(b) + " by " + to_string(c) : "envelope " + to_string(a) + " by " + to_string(b)), 4, {}, {}};
  for (int d = 0; d < 3; d++) for (int top = 0; top < 2; top++) {
    int u = (d + 1) % 3, v = (d + 2) % 3; if (!side[u] || !side[v]) continue;
    for (int i = 0; i < side[u]; i++) for (int j = 0; j < side[v]; j++) {
      vector<Spot> q; for (auto [x, y] : {pair{0, 0}, {1, 0}, {1, 1}, {0, 1}}) { Spot p; p[d] = c ? top * side[d] : top; p[u] = i + x; p[v] = j + y; q.push_back(p); }
      if (!top) reverse(q.begin(), q.end());
      s.cells.push_back(q);
    }
  }
  nameSides(s, [&](Spot p) { if (!c && (!p[0] || p[0] == 2 * a || !p[1] || p[1] == 2 * b)) p[2] = 0; return p; }); return s;     // the envelope is closed along its rim
}
vector<Hinge> hinges(const Solid& s) {
  map<int, vector<pair<int, int>>> on; vector<Hinge> out;
  for (int c = 0; c < (int)s.cells.size(); c++) for (int i = 0; i < s.sides; i++) on[s.edge[c][i]].push_back({c, i});
  for (auto& [e, l] : on) { if (l.size() != 2) { printf("bad solid\n"); exit(1); } out.push_back({l[0].first, l[0].second, l[1].first, l[1].second}); }
  return out;
}

// directions: 0 to 5 on the triangle grid, 0 to 3 on squares
At step(int sides, int d) { static const At t[6] = {{1, 0}, {0, 1}, {-1, 1}, {-1, 0}, {0, -1}, {1, -1}}, q[4] = {{1, 0}, {0, 1}, {-1, 0}, {0, -1}}; return sides == 3 ? t[d] : q[d]; }
struct Piece { bool flat; vector<vector<At>> cells; vector<int> rim; vector<At> start; };
typedef array<int, 3> Key;                               // a cell of the plane, by the sum of its corners
Key keyOf(const vector<At>& c) { Key k{0, 0, 0}; for (auto p : c) { k[0] += p.first; k[1] += p.second; } return k; }

Piece unfold(const Solid& s, const vector<Hinge>& H, const vector<char>& kept) {
  int n = s.cells.size(), m = s.sides, turn = m == 3 ? 6 : 4; vector<vector<pair<int, int>>> over(n, vector<pair<int, int>>(m, {-1, -1}));
  for (size_t h = 0; h < H.size(); h++) if (kept[h]) { over[H[h].a][H[h].i] = {H[h].b, H[h].j}; over[H[h].b][H[h].j] = {H[h].a, H[h].i}; }
  vector<vector<At>> at(n); vector<vector<int>> dir(n, vector<int>(m)); vector<int> todo{0};
  auto put = [&](int c, int i, At p, int d) {            // side i of cell c starts at p in direction d
    at[c].resize(m); for (int k = 0; k < m; k++) { int j = (i + k) % m; at[c][j] = p; dir[c][j] = d; auto v = step(m, d); p = {p.first + v.first, p.second + v.second}; d = (d + turn / m) % turn; }
  };
  put(0, 0, {0, 0}, 0);
  for (size_t k = 0; k < todo.size(); k++) { int c = todo[k]; for (int i = 0; i < m; i++) { auto [b, j] = over[c][i]; if (b < 0 || !at[b].empty()) continue; put(b, j, at[c][(i + 1) % m], (dir[c][i] + turn / 2) % turn); todo.push_back(b); } }
  Piece p; p.cells = at; set<Key> used; for (auto& c : at) used.insert(keyOf(c)); p.flat = (int)used.size() == n && (int)todo.size() == n;
  int c = -1, i = -1; for (int a = 0; a < n && c < 0; a++) for (int k = 0; k < m; k++) if (over[a][k].first < 0) { c = a; i = k; break; }
  int c0 = c, i0 = i;
  do { p.rim.push_back(dir[c][i]); p.start.push_back(at[c][i]); i = (i + 1) % m; while (over[c][i].first >= 0) { auto [b, j] = over[c][i]; c = b; i = (j + 1) % m; } } while (c != c0 || i != i0);
  for (bool more = true; more;) {                        // a slit that ends inside the paper leaves the outline as it was
    more = false; int L = p.rim.size();
    for (int k = 0; k < L && L > 2; k++) if ((p.rim[k] + turn / 2) % turn == p.rim[(k + 1) % L]) {
      int a = max(k, (k + 1) % L), b = min(k, (k + 1) % L); for (int x : {a, b}) { p.rim.erase(p.rim.begin() + x); p.start.erase(p.start.begin() + x); } more = true; break;
    }
  }
  return p;
}

// Conway's test on the rim, then the count on wrapped paper
bool tile(const Solid& s, const Piece& p) {
  int L = p.rim.size(), turn = s.sides == 3 ? 6 : 4; vector<vector<char>> pal(L, vector<char>(L + 1, 0));       // pal[i][l]: the l steps from i on look the same after half a turn
  for (int l = 0; l <= L; l++) for (int i = 0; i < L; i++) pal[i][l] = l < 2 || (p.rim[i] == p.rim[(i + l - 1) % L] && pal[(i + 1) % L][l - 2]);
  auto two = [&](int i, int l) { for (int k = 0; k <= l; k++) if (pal[i][k] && pal[(i + k) % L][l - k]) return k; return -1; };
  for (int i = 0; i < L; i++) for (int a = L / 2; a >= 0; a--) for (int j = a; j + a <= L; j++) {
    bool ok = true; for (int k = 0; k < a && ok; k++) ok = p.rim[(i + k) % L] == (p.rim[(i + j + a - 1 - k) % L] + turn / 2) % turn;
    if (!ok) continue;
    int l1 = j - a, l2 = L - j - a, k1 = two((i + a) % L, l1), k2 = two((i + j + a) % L, l2); if (k1 < 0 || k2 < 0) continue;
    vector<At> twice;                                    // the centres of the half turns, times two
    auto centre = [&](int from, int l) { if (!l) return; At x = p.start[from % L], y = p.start[(from + l) % L]; twice.push_back({x.first + y.first, x.second + y.second}); };
    centre(i + a, k1); centre(i + a + k1, l1 - k1); centre(i + j + a, k2); centre(i + j + a + k2, l2 - k2);
    vector<At> shifts; if (a) { At x = p.start[i], y = p.start[(i + j + a) % L]; shifts.push_back({y.first - x.first, y.second - x.second}); }
    for (auto t : twice) shifts.push_back({t.first - twice[0].first, t.second - twice[0].second});
    if (twice.empty()) continue;
    // the grid of all shifts, as (g, u) and (0, h)
    long g = 0, u = 0, h = 0; for (auto [x, y] : shifts) { long X = x, Y = y; while (X) { long q = g / X; g -= q * X; u -= q * Y; swap(g, X); swap(u, Y); } h = gcd(h, labs(Y)); }
    if (!g || !h) continue;
    if (g < 0) { g = -g; u = -u; }
    long area = (long)p.cells.size() * 2, room = g * h * (s.sides == 3 ? 2 : 1); if (room != area) continue;
    set<Key> seen; int m = s.sides;
    auto add = [&](vector<At> c) { long X = 0, Y = 0; for (auto q : c) { X += q.first; Y += q.second; } long q = floor((double)X / (m * g)); X -= q * m * g; Y -= q * m * u; Y = ((Y % (m * h)) + m * h) % (m * h); return seen.insert({(int)X, (int)Y, 0}).second; };
    bool once = true;
    for (auto& c : p.cells) { vector<At> d; for (auto q : c) d.push_back({twice[0].first - q.first, twice[0].second - q.second}); once = add(c) && add(d) && once; }
    if (once && (long)seen.size() == area) return true;
  }
  return false;
}

double trees(const Solid& s, const vector<Hinge>& H) {   // how many cuts there are (Kirchhoff)
  int n = s.cells.size() - 1; vector<vector<double>> a(n, vector<double>(n)); double det = 1;
  for (auto& h : H) { if (h.a < n) a[h.a][h.a]++; if (h.b < n) a[h.b][h.b]++; if (h.a < n && h.b < n) { a[h.a][h.b]--; a[h.b][h.a]--; } }
  for (int i = 0; i < n; i++) { det *= a[i][i]; for (int j = i + 1; j < n; j++) { double f = a[j][i] / a[i][i]; for (int k = i; k < n; k++) a[j][k] -= f * a[i][k]; } }
  return round(det);
}
struct Count { long all = 0, lies = 0, tiles = 0; };
void look(const Solid& s, const vector<Hinge>& H, const vector<char>& kept, Count& c) { auto p = unfold(s, H, kept); c.all++; if (!p.flat) return; c.lies++; c.tiles += tile(s, p); }
void every(const Solid& s, const vector<Hinge>& H, Count& c) {      // every way to leave just enough hinges
  vector<char> kept(H.size(), 0); int n = s.cells.size();
  function<void(size_t, vector<int>, int)> go = [&](size_t h, vector<int> up, int left) {
    if (!left) { look(s, H, kept, c); return; }
    if (H.size() - h < (size_t)left) return;
    int a = up[H[h].a], b = up[H[h].b];
    if (a != b) { auto v = up; for (int& x : v) if (x == a) x = b; kept[h] = 1; go(h + 1, v, left - 1); kept[h] = 0; }
    go(h + 1, up, left);
  };
  vector<int> up(n); iota(up.begin(), up.end(), 0); go(0, up, n - 1);
}
void some(const Solid& s, const vector<Hinge>& H, long many, mt19937& r, Count& c) {
  int n = s.cells.size(); vector<int> o(H.size()); iota(o.begin(), o.end(), 0);
  while (many--) { shuffle(o.begin(), o.end(), r); vector<char> kept(H.size(), 0); vector<int> up(n); iota(up.begin(), up.end(), 0); function<int(int)> top = [&](int x) { return up[x] == x ? x : up[x] = top(up[x]); };
    for (int h : o) { int a = top(H[h].a), b = top(H[h].b); if (a != b) { up[a] = b; kept[h] = 1; } } look(s, H, kept, c); }
}

int main(int argc, char** argv) {
  long many = argc > 1 ? atol(argv[1]) : 20000; mt19937 r(20261223);
  printf("%-28s %14s %10s %10s %10s\n", "solid", "cuts there are", "opened", "lie flat", "pass test");
  vector<Solid> list = {tetrahedron(1), tetrahedron(2), tetrahedron(3), tetrahedron(5), box(1, 1, 0), box(2, 1, 0), box(2, 2, 0), box(3, 2, 0), box(3, 3, 0), box(5, 3, 0), box(8, 5, 0), box(1, 1, 1), box(2, 2, 2), box(3, 3, 3), box(5, 5, 5)};
  for (auto& s : list) { auto H = hinges(s); double t = trees(s, H); Count c; if (t < 3e6) every(s, H, c); else some(s, H, many, r, c); printf("%-28s %14.6g %10ld %10ld %10ld%s\n", s.name.c_str(), t, c.all, c.lies, c.tiles, t < 3e6 ? "  every cut" : ""); fflush(stdout); }
}
