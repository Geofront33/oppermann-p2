#include "dyadic_deficit_model.hpp"
#include <iostream>

// Diagnostics for the second marked column of the first deficit row. The
// arithmetic and the rectangle selection are the same as in the archive.
int main() {
  int a, z, y, penalty, focus, i, level;
  require(bool(std::cin >> a >> z >> y >> penalty >> focus >> i >> level));
  require(a == 1956 && z == 190 && y == 955 && penalty == 22 && focus == 16 &&
          i == 48 && level == 832);
  dyadic_adaptive::DeficitSupportModel model(1932, penalty, focus);
  model.extend(z);
  const Grid g;
  const prime_axis_rectangle::Bounds trunc(g, 1200);
  const int q = (level + 3) / 4;
  const int skip = std::min(q, std::max(0, a / 8 + 1 - i - 22));
  const i64 norm = up(i128(unit) * 248 * z, 400);
  const i64 early = skip * product(norm, 1);
  i64 sum = early;
  std::cout << "domain\t" << a << '\t' << z << '\t' << y << '\t' << i << '\t'
            << level << '\t' << q << '\t' << skip << '\t' << norm << '\t' << early << '\n';
  for (int r = skip; r < q; ++r) {
    const int k = q - r;
    const i64 sf = up(i128(unit) * squarefree_ppm(r), 1000000);
    i64 density = sf;
    I ordinary = 0, deficit = 0;
    if (k <= model.depth) {
      ordinary = model.AdaptiveModel::density(1, level, k);
      deficit = model.density(1, level, k);
      density = std::min<i64>(sf, deficit);
    }
    const auto rectangle = mark_rectangle(g, trunc, a, i, r, density);
    const i64 normalized = product(norm, rectangle.word);
    sum += normalized;
    std::cout << "rectangle\t" << r << '\t' << k << '\t' << sf << '\t' << ordinary << '\t'
              << deficit << '\t' << density << '\t' << rectangle.method << '\t'
              << rectangle.length << '\t' << rectangle.word << '\t' << normalized << '\n';
  }
  const int lo = std::max(z, 4 * i), hi = std::min(y, 4 * i + 4);
  const i64 weight = up(i128(unit) * (y - lo), y);
  const i64 mass = prime_mass(lo, hi);
  const i64 weighted_mass = std::min(product(weight, mass), mass - i64(i128(unit) * (hi - lo) / y));
  const i64 relative = model.error(1, level);
  std::cout << "harmonic\t" << lo << '\t' << hi << '\t' << weight << '\t' << mass << '\t'
            << weighted_mass << '\t' << model.orders[1][level] << '\t'
            << model.current[1][level] << '\t' << relative << '\t'
            << product(weighted_mass, unit + relative) << '\n';
  std::cout << "spatial\t" << sum << '\t' << product(weight, sum) << '\n';
}
