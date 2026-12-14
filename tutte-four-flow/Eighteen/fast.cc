#include <bits/stdc++.h>
using namespace std;
struct G {
  unsigned d[20] = {};
  void flip(int a, int b) {
    d[a] ^= 1u << b;
    d[b] ^= 1u << a;
  }
  int red() {
    bool change = true;
    while (change) {
      change = false;
      for (int i = 0; i < 20; i++)
        if (d[i] && __builtin_popcount(d[i]) <= 2) {
          change = true;
          int a = __builtin_ctz(d[i]);
          flip(i, a);
          if (d[i]) {
            int b = __builtin_ctz(d[i]);
            flip(i, b);
            if (!((d[a] >> b) & 1))
              flip(a, b);
          }
          break;
        }
    }
    int m = 0;
    for (auto u : d)
      m += __builtin_popcount(u);
    return m / 2;
  }
};
unordered_set<string> bad;
vector<pair<int, int>> steps;
bool rec(G g) {
  int m = g.red();
  if (m < 15)
    return false;
  int v = -1;
  for (int i = 0; i < 20; i++)
    if (__builtin_popcount(g.d[i]) > 3) {
      v = i;
      break;
    }
  if (m == 15) {
    if (v >= 0)
      return false;
    for (int i = 0; i < 20; i++)
      if (g.d[i])
        for (int j = 0; j < i; j++)
          if (g.d[j])
            if (__builtin_popcount(g.d[i] & g.d[j]) != 1 - int(g.d[i] >> j & 1))
              return false;
    return true;
  }
  string key((char *)g.d, sizeof g.d);
  if (bad.count(key))
    return false;
  for (int i = 0; i < 20; i++)
    if (v < 0 || i == v)
      for (int j = (v < 0 ? i + 1 : 0); j < 20; j++)
        if (g.d[i] >> j & 1) {
          G t = g;
          t.flip(i, j);
          if (rec(t)) {
            steps.emplace_back(min(i, j), max(i, j));
            return true;
          }
        }
  if (bad.size() > 1200000)
    bad.clear();
  bad.insert(key);
  return false;
}
int main() {
  int n;
  while (cin >> n) {
    G g;
    for (int i = 0; i < n; i++) {
      int a, b;
      cin >> a >> b;
      g.flip(a, b);
    }
    steps.clear();
    bool ok = rec(g);
    if (!ok) {
      cout << "null" << endl;
      continue;
    }
    reverse(steps.begin(), steps.end());
    cout << "[";
    int k = 0;
    for (auto p : steps) {
      if (k++)
        cout << ",";
      cout << "[[" << p.first << "," << p.second << "]]";
    }
    cout << "]" << endl;
  }
}
