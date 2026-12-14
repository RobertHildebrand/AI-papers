#include <bits/stdc++.h>
using namespace std;
int main() {
  int n, m;
  while (cin >> n >> m) {
    vector<int> d(n);
    vector<pair<int, int>> G;
    for (int i = 0; i < m; i++) {
      int a, b;
      cin >> a >> b;
      d[a]++;
      d[b]++;
      G.push_back({a, b});
    }
    vector<unsigned long long> E;
    for (auto [i, j] : G)
      E.push_back((1ull << (2 * i)) | (1ull << (2 * j)));
    vector<bool> ok(1ull << (2 * n));
    ok[0] = 1;
    // Each orbit has four states. A nonzero label moves to any OTHER state.
    for (auto e : E) {
      for (unsigned long long i = 0; i < ok.size(); i++)
        if ((i & (3 * (e & -e))) == 0) {
          unsigned long long j = i ^ e, k = i ^ (2 * e), l = j ^ (2 * e);
          int s = ok[i] + ok[j] + ok[k] + ok[l];
          ok[i] = s - ok[i];
          ok[j] = s - ok[j];
          ok[k] = s - ok[k];
          ok[l] = s - ok[l];
        }
    }
    map<pair<int, int>, int> C;
    int cnt = 0;
    for (int i = 0; i < ok.size(); i++)
      if (!ok[i]) {
        int z = 0, w = 0, h = 0;
        for (int j = 0; j < n; j++) {
          int b = (i >> (2 * j)) & 3;
          z ^= b;
          if (d[j] == 4 && b)
            z |= 4;
          if (d[j] == 3 && b)
            h++;
          if (b)
            w++;
        }
        if (!z) {
          C[{h, w}]++;
          cnt++;
        }
      }
    cout << n << " " << cnt << ": ";
    for (auto [a, v] : C)
      cout << a.first << "," << a.second << "=" << v << " ";
    cout << endl;
  }
}
