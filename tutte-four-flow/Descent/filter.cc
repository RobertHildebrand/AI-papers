#include <bits/stdc++.h>
using namespace std;
using U = unsigned long long;
struct Edge {
  int a, b;
  bool lastA, lastB;
};
Edge L[60];
int m, bal[64];
bool solve(int i) {
  if (i == m)
    return true;
  auto [a, b, x, y] = L[i];
  int f = x ? bal[a] : y ? bal[b] : -1;
  if (f == 0 || (x && y && bal[a] != bal[b]))
    return false;
  for (int t = f < 0 ? 1 : f; t <= (f < 0 ? (i ? 3 : 1) : f); t++) {
    bal[a] ^= t;
    bal[b] ^= t;
    if (solve(i + 1))
      return true;
    bal[a] ^= t;
    bal[b] ^= t;
  }
  return false;
}
bool flow(U *G) {
  U d[64];
  memcpy(d, G, sizeof d);
  memset(bal, 0, sizeof bal);
  m = 0;
  while (1) {
    int a = -1, b = -1;
    for (int i = 0; i < 64; i++)
      if (d[i] &&
          (a < 0 || __builtin_popcountll(d[i]) < __builtin_popcountll(d[a])))
        a = i;
    if (a < 0)
      return solve(0);
    for (U z = d[a]; z; z &= z - 1) {
      int j = __builtin_ctzll(z);
      if (b < 0 || __builtin_popcountll(d[j]) < __builtin_popcountll(d[b]))
        b = j;
    }
    d[a] ^= 1ULL << b;
    d[b] ^= 1ULL << a;
    L[m++] = {a, b, !d[a], !d[b]};
  }
}
extern "C" int check(const unsigned char *edges, int len) {
  U d[64] = {};
  for (int i = 0; i < len; i += 2) {
    int a = edges[i], b = edges[i + 1];
    if (a == b || (d[a] >> b & 1) || (d[a] & d[b]))
      return 0;
    for (U z = d[a]; z; z &= z - 1)
      if (d[__builtin_ctzll(z)] & d[b])
        return 0;
    d[a] |= 1ULL << b;
    d[b] |= 1ULL << a;
  }
  if (flow(d))
    return 1;
  for (int i = 0; i < len; i += 2) {
    int a = edges[i], b = edges[i + 1];
    d[a] ^= 1ULL << b;
    d[b] ^= 1ULL << a;
    if (!flow(d))
      return -1 - i / 2;
    d[a] ^= 1ULL << b;
    d[b] ^= 1ULL << a;
  }
  return 3;
}
