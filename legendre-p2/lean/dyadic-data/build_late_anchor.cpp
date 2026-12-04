// Produce proposed rectangle bounds at a fixed sieve cutoff and model width. Lean checks
// each chosen support value, method, price and sum independently of the search.
#include <iostream>
#define main weighted_support_program_main
#include "../../verify_weighted_support.cpp"
#undef main

namespace {
struct WitnessCell {
  i64 density;
  RectangleChoice choice;
};

struct BinPrice {
  int level = 0;
  i64 main = 0;
  i64 error = 0;

  void consider(int candidate, i64 candidate_main, i64 candidate_error) {
    if (level == 0 || candidate_main + candidate_error < main + error) {
      level = candidate;
      main = candidate_main;
      error = candidate_error;
    }
  }
};
} // namespace

int main(int argc, char** argv) {
  if (argc != 4 && argc != 6) return 2;
  const int height = std::stoi(argv[1]);
  const int y = std::stoi(argv[2]);
  const int a = 4 * height;
  const int z = argc == 6 ? std::stoi(argv[4]) : 386;
  const int bank_width = argc == 6 ? std::stoi(argv[5]) : 1932;
  const std::string destination = argv[3];
  if (height < 955 || height > 1800 || z < 212 || y <= z || y > 2 * height ||
      z >= bank_width || z >= witness_levels(height)) return 2;

  Grid grid;
  Model search(witness_levels(height), true), bank(bank_width, true);
  search.extend(z);
  bank.extend(z);
  prime_axis_rectangle::Bounds bounds(grid, std::max(1200, height));
  const i64 normal = up(i128(unit) * 124 * z, 400);

  std::ofstream out;
  if (destination != "-") {
    out.open(destination, std::ios::binary);
    if (!out) return 3;
  }

  i64 total_main = 0, total_error = 0;
  const int pivot = (y + 3) / 4 - 21;
  for (int i = z / 4; i < pivot; ++i) {
    const int lo = std::max(z, 4 * i), hi = std::min(y, 4 * i + 4);
    const i64 weight = up(i128(unit) * (y - lo), y);
    const i64 mass = prime_mass(lo, hi);
    const i64 weighted = std::min(product(weight, mass), mass - i64(i128(unit) * (hi - lo) / y));
    int initial_level = 0;
    block_cost(height, z, y, i, normal, search, grid, 0, unit, false, &initial_level);
    initial_level = std::min(initial_level, bank_width - 1);

    auto witness = [&](int level, int slack, int r) -> WitnessCell {
      i64 density = up(i128(unit) * squarefree_ppm(r), 1000000);
      if (slack <= Model::depth) density = std::min<i64>(density, bank.profile[slack - 3][1][level]);
      return {density, mark_rectangle(grid, bounds, a, i, r, density)};
    };

    BinPrice best;
    // Only the last thirteen modulus bins of a level need its support profile.
    // The earlier bins share the same cumulative cost for all candidate levels.
    std::vector<i64> prefix{0};
    auto attempt = [&](int level) {
      if (level < 9 || level >= bank_width) return;
      const int q = (level + 3) / 4;
      const int start = std::max(0, q - Model::depth);
      try {
        while (int(prefix.size()) <= start) {
          const int r = int(prefix.size()) - 1;
          const i64 cost = witness(level, Model::depth + 1, r).choice.word;
          if (prefix.back() > 20 * unit || cost > unit) return;
          prefix.push_back(prefix.back() + product(normal, cost));
        }
        i64 sum = prefix[start];
        for (int r = start; r < q - 2; ++r) {
          const i64 cost = witness(level, q - r, r).choice.word;
          if (sum > 20 * unit || cost > unit) return;
          sum += product(normal, cost);
        }
        best.consider(level, product(weighted, unit + bank.error(1, level)), product(weight, sum));
      } catch (const std::logic_error&) {
        // The candidate includes a modulus bin outside the applicable rectangle bounds.
      }
    };
    for (int d = -48; d <= 48; d += 4) attempt(initial_level + d);
    const int middle = best.level;
    for (int d = -3; d <= 3; ++d) attempt(middle + d);
    if (!best.level) {
      std::cerr << "no applicable level for prime bin " << i << '\n';
      return 5;
    }

    if (out.is_open()) {
      const int q = (best.level + 3) / 4, size = q - 2;
      const int skip = std::min(size, std::max(0, a / 8 + 1 - (i + 22)));
      write_little(out, best.level, 2);
      write_little(out, size - skip, 2);
      write_little(out, best.main, 8);
      write_little(out, best.error, 8);
      for (int r = skip; r < size; ++r) {
        const auto cell = witness(best.level, q - r, r);
        write_little(out, cell.density, 6);
        write_little(out, cell.choice.word, 8);
        write_little(out, 8 * cell.choice.length + cell.choice.method, 2);
      }
    }
    total_main += best.main;
    total_error += best.error;
  }
  std::cout << height << ' ' << y << ' ' << total_main << ' ' << total_error << '\n';
}
