#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <utility>
#include <vector>
using i64 = long long;
using i128 = __int128_t;
constexpr i64 Q = i64(1) << 43;
constexpr int A = 128;
// C++ rounds a negative integer quotient toward zero, its ceiling here.
inline i64 ceildiv(i128 x, i64 d) {
  return i64(x < 0 ? x / d : (x + d - 1) / d);
}
inline i64 floorroot(i128 x) {
  i64 lo = 0, hi = 2 * Q + 1;
  while (hi - lo > 1) {
    i64 m = (lo + hi) / 2;
    if (i128(m) * m <= x)
      lo = m;
    else
      hi = m;
  }
  return lo;
}
struct Factor {
  int score, size;
  std::vector<i64> lo, hi;
};
struct Grid {
  std::vector<i64> lo, hi;
  Grid() : lo(A), hi(A) {
    i64 l = 2 * Q, h = 2 * Q;
    for (int j = A; j > 1; j /= 2) {
      l = floorroot(i128(l) * Q);
      i128 rad = i128(h) * Q;
      h = floorroot(rad);
      h += i128(h) * h < rad;
    }
    lo[0] = hi[0] = Q;
    for (int i = 1; i < A; ++i) {
      lo[i] = i64(i128(lo[i - 1]) * l / Q);
      hi[i] = ceildiv(i128(hi[i - 1]) * h, Q);
    }
  }
  i64 upper(int units) const {
    int k = units / A, r = units % A;
    if (r < 0) {
      k--;
      r += A;
    }
    if (k >= 0)
      return hi[r] << k;
    if (-k >= 44)
      return 1;
    return ceildiv(hi[r], i64(1) << (-k));
  }
  bool score_ok(int p, int v) const {
    if (v < 0)
      return false;
    // Every positive int already lies below 2^31. This also covers the
    // abstract prime blocks whose dyadic exponent exceeds the word size.
    if (v >= 31 * A)
      return true;
    return i128(p) * Q <= i128(lo[v % A]) * (i64(1) << (v / A));
  }
};
// A prime is assigned a score whose true dyadic power bounds it above.
// lo/hi enclose each elementary symmetric sum of reciprocal primes in the
// block.
inline std::vector<Factor> groups(const Grid &grid, int zpow, int S) {
  int z = 1 << zpow;
  std::vector<unsigned char> prime(z, 1);
  prime[0] = prime[1] = 0;
  for (int p = 2; p * p < z; ++p)
    if (prime[p])
      for (int q = p * p; q < z; q += p)
        prime[q] = 0;
  std::vector<std::vector<int>> bins(A * zpow + 2);
  int score = 0;
  for (int p = 2; p < z; ++p)
    if (prime[p]) {
      while (!grid.score_ok(p, score))
        ++score;
      bins.at(score).push_back(p);
    }
  std::vector<Factor> gs;
  for (int v = 1; v < (int)bins.size(); ++v)
    if (!bins[v].empty()) {
      int c = bins[v].size(), d = std::min(c, S / v);
      Factor f{v, c, std::vector<i64>(d + 1), std::vector<i64>(d + 1)};
      f.lo[0] = f.hi[0] = Q;
      for (int p : bins[v])
        for (int j = d; j >= 1; --j) {
          f.lo[j] += f.lo[j - 1] / p;
          f.hi[j] += ceildiv(f.hi[j - 1], p);
        }
      gs.push_back(std::move(f));
    }
  return gs;
}
inline i64 addterm(i64 prev, const Factor &f, int j) {
  return ceildiv(i128(prev) * (prev >= 0 ? f.hi[j] : f.lo[j]), Q);
}
// Extremes of the two normalized triangular-kernel errors over all d/H <= x/Q.
inline std::pair<i64, i64> errors(i64 x) {
  i64 x2 = ceildiv(i128(x) * x, Q);
  if (x <= Q / 4096)
    return {x2, x2};
  i64 T = 2 * x, n = Q / T, v = Q - n * T;
  i64 upper = ceildiv(Q, 4 * (n + 1) * (n + 2)),
      lower = ceildiv(Q, (2 * n + 3) * (2 * n + 3));
  if (n > 0 && i128(v) * (2 * n + 1) <= i128(n) * T)
    upper = std::max(upper, ceildiv(Q, 4 * n * (n + 1)));
  else
    upper = std::max(upper, ceildiv(i128(v) * (T - v), Q));
  if (2 * v <= T)
    lower = std::max(lower, ceildiv(Q, (2 * n + 1) * (2 * n + 1)));
  else
    lower = std::max(lower, ceildiv(i128(T - v) * (T - v), Q));
  return {upper, lower};
}
// Old pos/neg bound the positive/negative residual sum after the smaller
// blocks. Retain a block prefix ending in a positive signed term, or the
// entire block.
inline void apply_group(const Factor &f, std::vector<i64> &pos,
                        std::vector<i64> &neg) {
  if (pos.empty() || pos.size() != neg.size() || f.score <= 0 || f.size < 0)
    std::abort();
  if (!f.size)
    return;
  int S = static_cast<int>(pos.size()) - 1;
  int needed = std::min(f.size, S / f.score);
  if (f.lo.size() <= static_cast<std::size_t>(needed) ||
      f.hi.size() <= static_cast<std::size_t>(needed))
    std::abort();
  std::vector<i64> pp = pos, nn(S + 1);
  for (int s = 0; s <= S; ++s) {
    i64 pc = pos[s], nc = neg[s];
    int n = std::min(f.size, (S - s) / f.score);
    for (int j = 1; j <= n; ++j) {
      int k = s + j * f.score;
      pc += addterm((j & 1) ? neg[k] : pos[k], f, j);
      nc += addterm((j & 1) ? pos[k] : neg[k], f, j);
      if (j % 2 == 0 || j == f.size)
        pp[s] = std::min(pp[s], pc);
      if (j % 2 == 1 || j == f.size)
        nn[s] = std::min(nn[s], nc);
    }
  }
  pos.swap(pp);
  neg.swap(nn);
}
