#include <algorithm>
#include <cassert>
#include <vector>
using namespace std;
using Mask = unsigned long long;
struct Forest {
  int p[64];
  Forest() {
    for (int i = 0; i < 64; i++)
      p[i] = i;
  }
  int root(int a) { return p[a] == a ? a : p[a] = root(p[a]); }
  void merge(int a, int b) { p[root(a)] = root(b); }
};
// Build fundamental cycles by tracking paths in each tree.
extern "C" int alternate(const unsigned char *e, int n, int omit) {
  Mask X[64] = {}, odd = 0;
  Forest F;
  vector<Mask> basis;
  for (int i = 0; i < n; i++)
    if (i != omit) {
      int a = e[2 * i], b = e[2 * i + 1];
      odd ^= (1ULL << a) ^ (1ULL << b);
      Mask delta = X[a] ^ X[b] ^ (1ULL << i);
      if (F.root(a) == F.root(b))
        basis.push_back(delta);
      else {
        for (int j = 0; j < 64; j++)
          if (F.root(j) == F.root(a))
            X[j] ^= delta;
        F.merge(a, b);
      }
    }
  Mask C = 0;
  for (Mask s = 0; s < (1ULL << basis.size()); s++) {
    if (s)
      C ^= basis[__builtin_ctzll(s)];
    // An isolated odd vertex cannot be repaired.
    Mask covered = 0;
    for (Mask z = C; z; z &= z - 1) {
      int i = __builtin_ctzll(z);
      covered |= (1ULL << e[2 * i]) | (1ULL << e[2 * i + 1]);
    }
    if (odd & ~covered)
      continue;
    Forest H;
    for (Mask z = C; z; z &= z - 1) {
      int i = __builtin_ctzll(z);
      H.merge(e[2 * i], e[2 * i + 1]);
    }
    Mask parity = 0;
    for (Mask z = odd; z; z &= z - 1)
      parity ^= 1ULL << H.root(__builtin_ctzll(z));
    if (!parity)
      return 1;
  }
  return 0;
}
