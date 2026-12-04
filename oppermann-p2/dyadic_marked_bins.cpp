#include "arithmetic/marked.hpp"

#include <iostream>
#include <sstream>
#include <string>

int main() {
  constexpr int max_level = 1931;
  Model model(max_level + 1);
  Grid grid;
  prime_axis_rectangle::Bounds bounds(grid, 1200);

  for (std::string line; std::getline(std::cin, line);) {
    std::istringstream row(line);
    int anchor, z, y;
    if (!(row >> anchor >> z >> y) || anchor < 2096 || anchor > 2603 ||
        z < 212 || y <= z || y > anchor / 2) {
      throw std::runtime_error("invalid lower dyadic row");
    }
    model.extend(z);
    const i64 norm = up(i128(unit) * 248 * z, 400);
    std::cout << anchor << ' ' << z << ' ' << y;
    for (int i = z / 4; i < (y + 3) / 4; ++i) {
      int level;
      if (!(row >> level) || level < 9 || level > max_level) {
        throw std::runtime_error("invalid marked-prime level");
      }
      const int q = (level + 3) / 4;
      const int last_bit = q - 3;
      const int skip = std::min(last_bit + 1, std::max(0, anchor / 8 + 1 - i - 22));
      i64 sum = skip * product(norm, 1);
      for (int bit = skip; bit <= last_bit; ++bit) {
        i64 density = up(i128(unit) * squarefree_ppm(bit), 1000000);
        if (q - bit <= 15) {
          density = std::min<i64>(density, model.profile[q - bit - 3][1][level]);
        }
        sum += product(norm, mark_rectangle(grid, bounds, anchor, i, bit, density).word);
      }
      const int lo = std::max(z, 4 * i);
      const int hi = std::min(y, 4 * i + 4);
      const i64 weight = up(i128(unit) * (y - lo), y);
      const i64 mass = prime_mass(lo, hi);
      const i64 weighted_mass = std::min(product(weight, mass), mass - i64(i128(unit) * (hi - lo) / y));
      const i64 harmonic = product(weighted_mass, unit + model.error(1, level));
      const i64 error = product(weight, sum);
      std::cout << ' ' << harmonic << ':' << error;
    }
    std::string extra;
    if (row >> extra) {
      throw std::runtime_error("unexpected extra level data");
    }
    std::cout << '\n';
  }
}
