#include "dyadic_deficit_model.hpp"
#include <iostream>

// Print the selected directed D5/D6/D7 branch for each non-early modulus
// of the first D9 row. Only slack two uses the full-deficit profile.
int main(int argc, char **argv) {
  const int slackThreeWidth = argc == 2 ? std::stoi(argv[1]) : 0;
  int a, z, y, penalty, focus;
  require(bool(std::cin >> a >> z >> y >> penalty >> focus));
  require(a == 1956 && z == 190 && y == 955 && penalty == 22 && focus == 16);
  const Grid g;
  const prime_axis_rectangle::Bounds trunc(g, 1200);
  dyadic_adaptive::DeficitSupportModel model(833, penalty, focus);
  model.extend(z);
  const i64 norm = up(i128(unit) * 248 * z, 400);
  const int height = a / 4, quarter = a % 4;
  for (int i = z / 4; i < (y + 3) / 4; ++i) {
    int level;
    require(bool(std::cin >> level) && 8 < level && level < 833);
    const int q = (level + 3) / 4;
    const int skip = std::min(q, std::max(0, a / 8 + 1 - i - 22));
    const int lo = std::max(z, 4 * i), hi = std::min(y, 4 * i + 4);
    const i64 weight = up(i128(unit) * (y - lo), y);
    i64 sum = skip * product(norm, 1);
    for (int r = skip; r < q; ++r) {
      const int slack = q - r, d = i + r;
      i64 rho = up(i128(unit) * squarefree_ppm(r), 1000000);
      if (slack <= model.depth) {
        rho = std::min<i64>(rho, model.AdaptiveModel::density(1, level, slack));
      }
      if (slack == 2 || (slack == 3 && level < slackThreeWidth)) {
        rho = std::min<i64>(rho, model.fullDeficitDensity(1, level, slack));
      }
      const auto selected = mark_rectangle(g, trunc, a, i, r, rho);
      sum += product(norm, selected.word);
      if (selected.method == 0) {
        const int num = 4 * (2 * d - height) - quarter;
        std::cout << "cell\t" << i << '\t' << r << '\t' << rho << "\t0\t0\t"
                  << power(g, num, 8) << '\t' << power(g, num, 4) << "\t0\t0\t0\t"
                  << selected.word << '\n';
        continue;
      }
      const bool primeAxis = selected.method == 2 || selected.method == 4;
      const int p = primeAxis ? i : r, t = primeAxis ? r : i;
      const int j = selected.method < 3 ? p : selected.length;
      const int diagonal = 4 * (2 * d - j - height) - quarter;
      const int positive = 4 * (8 * d - 4 * t + 2 * j - 2 * p - 3 * height) - 3 * quarter;
      const int negative = 4 * (8 * d + 2 * p - 2 * j - 5 * height) - 5 * quarter;
      std::cout << "cell\t" << i << '\t' << r << '\t' << rho << '\t' << selected.method << '\t' << j
                << '\t' << power(g, diagonal, 8) << '\t' << power(g, positive, 32)
                << '\t' << power(g, negative, 32) << '\t' << power(g, j - p, 1)
                << '\t' << (selected.method == 4 ? power(g, -j, 8) : 0) << '\t' << selected.word << '\n';
    }
    const i64 mass = prime_mass(lo, hi);
    const i64 weighted = std::min(product(weight, mass), mass - i64(i128(unit) * (hi - lo) / y));
    const i64 harmonic = product(weighted, unit + model.error(1, level));
    std::cout << "column\t" << i << '\t' << level << '\t' << q << '\t' << skip
              << '\t' << harmonic << '\t' << product(weight, sum) << '\n';
  }
  int extra;
  require(!(std::cin >> extra));
}
