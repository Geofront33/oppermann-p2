#ifdef OP_WEIGHTED_SUPPORT
#include "dyadic_deficit_model.hpp"
using SieveModel = dyadic_adaptive::DeficitSupportModel;
#else
#include "dyadic_adaptive_model.hpp"
using SieveModel = dyadic_adaptive::AdaptiveModel;
#endif

#include <iostream>
#include <map>
#include <sstream>
#include <string>

int main() {
  constexpr int max_level = 1931;
  std::map<std::pair<int, int>, SieveModel> models;
  Grid grid;
  prime_axis_rectangle::Bounds bounds(grid, 1200);

  for (std::string line; std::getline(std::cin, line);) {
    std::istringstream row(line);
    int anchor, z, y, penalty, focus;
    if (!(row >> anchor >> z >> y >> penalty >> focus) || anchor < 1880 || anchor > 2603 ||
        z < 160 || y <= z || y > anchor / 2 ||
        penalty < 0 || penalty > 128 || focus < 1 || focus > 32) {
      throw std::runtime_error("invalid lower dyadic row");
    }
    auto entry = models.try_emplace(std::pair{penalty, focus}, max_level + 1, penalty, focus);
    auto &model = entry.first->second;
    model.extend(z);
    const i64 norm = up(i128(unit) * 248 * z, 400);
    std::cout << anchor << ' ' << z << ' ' << y << ' ' << penalty << ' ' << focus;
    for (int i = z / 4; i < (y + 3) / 4; ++i) {
      int level;
      if (!(row >> level) || level < 9 || level > max_level) {
        throw std::runtime_error("invalid marked-prime level");
      }
      const int q = (level + 3) / 4;
      const int last_bit = q - 1;
      const int skip = std::min(last_bit + 1, std::max(0, anchor / 8 + 1 - i - 22));
      i64 sum = skip * product(norm, 1);
      for (int bit = skip; bit <= last_bit; ++bit) {
        i64 density = up(i128(unit) * squarefree_ppm(bit), 1000000);
        if (q - bit <= 15) {
          density = std::min<i64>(density, model.density(1, level, q - bit));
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
