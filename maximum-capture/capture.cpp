#include <bits/stdc++.h>
using namespace std;
using V = vector<double>;
using I = vector<int>;
using Clock = chrono::steady_clock;
struct Opt {
  int n, m, k, mode;
  const double *w, *a;
  double best = -1, upper = 0, eps, limit;
  I ans;
  long nodes = 0, caps = 0, singles = 0;
  bool stop = false;
  Clock::time_point t0 = Clock::now();
  V h;
  double tm() { return chrono::duration<double>(Clock::now() - t0).count(); }
  void add(V &s, int i) {
    for (int j = 0; j < m; j++)
      s[j] += a[i * m + j];
  }
  double val(const V &s) {
    double t = 0;
#pragma omp simd reduction(+ : t)
    for (int j = 0; j < m; j++)
      t += w[j] * (s[j] / (1 + s[j]));
    return t;
  }
  double gain(const V &s, int i) {
    const double *b = a + i * m;
    double t = 0;
#pragma omp simd reduction(+ : t)
    for (int j = 0; j < m; j++)
      t += w[j] * (b[j] / (1 + s[j] + b[j])) / (1 + s[j]);
    return t;
  }
  void greedy() {
    V s(m);
    I z;
    vector<bool> used(n);
    for (int r = 0; r < k; r++) {
      int p = -1;
      double u = -1;
      for (int i = 0; i < n; i++)
        if (!used[i]) {
          double t = gain(s, i);
          if (t > u)
            p = i, u = t;
        }
      z.push_back(p);
      used[p] = true;
      add(s, p);
    }
    ans = z;
    best = val(s);
    for (int pass = 0; pass < 3; pass++) {
      bool change = false;
      for (int r = 0; r < k; r++) {
        V b(m);
        for (int i : z)
          if (i != z[r])
            add(b, i);
        int p = z[r];
        double u = gain(b, p);
        for (int i = 0; i < n; i++)
          if (!used[i]) {
            double t = gain(b, i);
            if (t > u + eps)
              p = i, u = t;
          }
        if (p != z[r]) {
          used[z[r]] = false;
          used[p] = true;
          z[r] = p;
          add(b, p);
          double v = val(b);
          if (v > best)
            best = v, ans = z;
          change = true;
        }
      }
      if (!change)
        break;
    }
  }
  void update(const I &z, const V &s, const I &ord, int r) {
    V u = s;
    for (int l = 0; l < r; l++)
      add(u, ord[l]);
    double t = val(u);
    if (t > best) {
      best = t;
      ans = z;
      ans.insert(ans.end(), ord.begin(), ord.begin() + r);
    }
  }
  void search(I z, V s, I ord, int r, double parent) {
    if (stop || parent <= best + eps)
      return;
    nodes++;
    if (tm() > limit) {
      stop = true;
      return;
    }
    if (!r || int(ord.size()) == r) {
      update(z, s, ord, r);
      return;
    }
    V g(n);
    double L = val(s);
    for (int i : ord)
      g[i] = gain(s, i);
    V d;
    auto cmp = [&](int i, int j) { return g[i] > g[j]; };
    int rounds = mode == 0 ? 1 : (m > 2000 ? 3 : 6);
    // A singleton scan is sufficient when the remaining demand has little
    // overlap.
    if (mode == 3) {
      ++singles;
      sort(ord.begin(), ord.end(), cmp);
      double sum = 0;
      for (int q = 0; q < r; q++)
        sum += g[ord[q]];
      if (r == 1 || sum <= 1.06 * max(0., best - L))
        rounds = 1;
      else
        rounds = 12;
    }
    double bound = parent;
    double lastgap = 1.e100;
    V anchor;
    if (mode == 3 && rounds > 1 && z.empty()) {
      anchor.assign(m, 0.);
      for (int i : ans)
        add(anchor, i);
    }
    for (int it = 0; it < rounds; it++) {
      if (it) {
        ++caps;
        // Average conditional dual prices for active customers
        if (it == 1)
          d.assign(m, 0);
        for (int j = 0; j < m; j++) {
          double v = 0, b = 1 + s[j];
          for (int q = 0; q < r; q++) {
            double u = a[ord[q] * m + j];
            v += u / b;
          }
          if (mode == 3 && it == 1) {
            if (!anchor.empty())
              v = anchor[j];
            d[j] = v / (1 + v);
          } else
            d[j] += 2. / (it + 2) * (v / (1 + v) - d[j]);
        }
        L = 0;
        for (int j = 0; j < m; j++)
          L += w[j] * (s[j] + d[j] * d[j]) / (1 + s[j]);
        for (int i : ord) {
          double u = 0;
          const double *p = a + i * m;
#pragma omp simd reduction(+ : u)
          for (int j = 0; j < m; j++) {
            double b = 1 + s[j], f = p[j] / (b + p[j]), t = d[j];
            u += (w[j] / b) *
                 (f > t ? f - t * t : p[j] / b * ((1 - t) * (1 - t)));
          }
          g[i] = u;
        }
      }
      sort(ord.begin(), ord.end(), cmp);
      double ub = L;
      for (int q = 0; q < r; q++)
        ub += g[ord[q]];
      bound = min(bound, ub);
      if (nodes == 1)
        upper = bound;
      if (bound <= best + eps)
        return;
      update(z, s, ord, r);
      if (r == 1 || bound <= best + eps)
        return;
      I left;
      int cnt = 0;
      for (int l = 0; l < (int)ord.size(); l++) {
        int i = ord[l];
        if (mode != 2 && l < r && ub - g[i] + g[ord[r]] <= best + eps) {
          z.push_back(i);
          add(s, i);
          cnt++;
        } else if (l < r || ub - g[ord[r - 1]] + g[i] > best + eps)
          left.push_back(i);
      }
      if (mode != 2 && (cnt || left.size() + ord.size() / 10 < ord.size() ||
                        (mode != 3 && left.size() < ord.size()))) {
        if (int(left.size()) >= r - cnt)
          search(move(z), move(s), move(left), r - cnt, bound);
        return;
      }
      if (mode == 3 && it >= 2 && bound - best >= .97 * lastgap)
        break;
      lastgap = bound - best;
    }
    if (mode == 3) {
      // Enumerate by first chosen site. The sorted suffix prices are valid
      // simultaneously for every child. Never rescan an exclusion chain.
      for (int l = 0; l + r <= int(ord.size()) && !stop; l++) {
        double suffix = L;
        for (int q = 0; q < r; q++)
          suffix += g[ord[l + q]];
        if (min(bound, suffix) <= best + eps)
          break;
        V b = s;
        add(b, ord[l]);
        z.push_back(ord[l]);
        search(z, move(b), I(ord.begin() + l + 1, ord.end()), r - 1,
               min(bound, suffix));
        z.pop_back();
      }
      return;
    }
    int p = ord.front();
    ord.erase(ord.begin());
    auto b = s;
    add(b, p);
    z.push_back(p);
    search(z, move(b), ord, r - 1, bound);
    z.pop_back();
    search(move(z), move(s), move(ord), r, bound);
  }
};
extern "C" int solve(int n, int m, int k, double *w, double *a, int mode,
                     double T, int *out, double *stats) {
  Opt o{n, m, k, mode, w, a};
  o.limit = T;
  o.upper = accumulate(w, w + m, 0.);
  o.eps = o.upper * 1e-11;
  o.greedy();
  if (mode == -1) {
    copy(o.ans.begin(), o.ans.end(), out);
    stats[0] = stats[2] = o.best;
    return 0;
  }
  I ord(n);
  iota(ord.begin(), ord.end(), 0);
  stats[2] = o.best;
  o.search({}, V(m), ord, k, o.upper);
  copy(o.ans.begin(), o.ans.end(), out);
  stats[0] = o.best;
  stats[1] = o.nodes;
  stats[3] = o.upper;
  if (mode == 3) {
    stats[4] = o.caps;
    stats[5] = o.singles;
  }
  return !o.stop;
}
