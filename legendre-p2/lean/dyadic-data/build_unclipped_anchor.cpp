// Select a scored level and a valid mark-rectangle bound in each prime bin.
// Lean checks the upper model, all directed roundings and every priced cell.
#define main weighted_support_program_main
#include "../../verify_weighted_support.cpp"
#undef main
#include <filesystem>
#include <iostream>

namespace {
int read16(std::istream &in) {
  const int a = in.get(), b = in.get();
  if (a < 0 || b < 0)
    throw std::runtime_error("truncated level data");
  return a + (b << 8);
}

std::vector<int> old_levels(const std::filesystem::path &root) {
  std::ifstream in(root / "high-1799.bin", std::ios::binary);
  std::vector<int> levels(901);
  for (int i = 727 / 4; i < (3566 + 3) / 4 - 21; ++i) {
    levels[i] = read16(in);
    const auto cells = read16(in);
    in.seekg(16 + 16 * cells, std::ios::cur);
    if (!in)
      throw std::runtime_error("invalid reference level data");
  }
  return levels;
}

// Only the upper error of the unclipped sieve enters these witnesses.
RosserState error_table(const std::filesystem::path &root, int z) {
  const int cut = (z / 256) * 256;
  std::ifstream in(root / "scored-starts" / (std::to_string(cut) + ".bin"),
                   std::ios::binary);
  RosserState state{std::vector<I>(28252), std::vector<I>(28252)};
  for (auto &side : state) {
    for (auto &w : side) {
      w = 0;
      for (int j = 0; j < 8; ++j) {
        const int b = in.get();
        if (b < 0)
          throw std::runtime_error("missing saved error word");
        w |= I(b) << (8 * j);
      }
    }
  }
  if (in.get() != EOF)
    throw std::runtime_error("unexpected error data");
  const auto groups = small_primes();
  auto next = state;
  for (int v = cut + 1; v <= z; ++v)
    add_score_coefficients(v, marked_coeff(v, groups), state, next);
  return state;
}

struct Cell {
  i64 rho;
  RectangleChoice choice;
};

struct Pick {
  int level = 0;
  i64 main = 0, error = 0;
};
} // namespace

int main(int argc, char **argv) {
  if (argc != 5 && argc != 6)
    return 2;
  const bool geometric = argc == 6;
  if (geometric && std::string(argv[5]) != "--geometric")
    return 2;
  const std::filesystem::path root = argv[1];
  const int h = std::stoi(argv[2]), gap = std::stoi(argv[3]);
  const std::string file = argv[4];
  if (h < 1799 || h > 3608 || gap < 0 || gap > 64)
    return 2;
  const int z = (404 * h + 500) / 1000, Y = 2 * h - gap,
            pivot = (Y + 3) / 4 - 21;
  const i64 normal = up(i128(unit) * 124 * z, 400);
  const auto rates = error_table(root, z);
  const auto reference = old_levels(root);
  Grid g;
  prime_axis_rectangle::Bounds bounds(g, h);
  std::ofstream out;
  if (file != "-") {
    out.open(file, std::ios::binary);
    if (!out)
      return 3;
  }
  i64 all_main = 0, all_error = 0;
  for (int i = z / 4; i < pivot; ++i) {
    const int lo = std::max(z, 4 * i), hi = std::min(Y, 4 * i + 4);
    const i64 weight = up(i128(unit) * (Y - lo), Y), mass = prime_mass(lo, hi);
    const i64 weighted =
        std::min(product(weight, mass), mass - i64(i128(unit) * (hi - lo) / Y));
    const int first = std::max(0, h / 2 + 1 - (i + 22));
    // Largely homogeneous exponents provide a search hint from an earlier
    // anchor.
    const int ri = std::clamp((1799 * i + h / 2) / h, 181, 870);
    const int hint = reference[ri] * h / 1799;
    const int radius = 192;
    const int start = std::max(9, hint - radius),
              stop = std::min(2 * h + 16, hint + radius);
    std::vector<Cell> cells;
    std::vector<i64> prefix{0};
    Pick best;
    for (int j = start; j <= stop; ++j) {
      const int count = (j + 3) / 4 - 2, skipped = std::min(count, first);
      i64 sum = 0;
      if (geometric) {
        if (count <= first)
          continue;
        const i64 rho = first >= 15 ? up(i128(unit) * 623000, 1000000) : unit;
        if (int(cells.size()) < count - skipped) {
          RectangleChoice method;
          try {
            method = mark_rectangle(g, bounds, 4 * h, i, count - 1, rho, first);
          } catch (const std::logic_error &) {
            break;
          }
          if (method.word > unit)
            break;
          cells.resize(count - skipped, {rho, method});
        }
        const auto &method = cells[count - skipped - 1].choice;
        const int multiplier = method.method == 3 ? 6 : 4;
        sum = skipped * product(normal, 1) +
              multiplier * product(normal, method.word);
      } else {
        while (int(cells.size()) < count - skipped) {
          const int r = first + cells.size();
          const i64 rho = up(i128(unit) * squarefree_ppm(r), 1000000);
          RectangleChoice c;
          try {
            c = mark_rectangle(g, bounds, 4 * h, i, r, rho);
          } catch (const std::logic_error &) {
            break;
          }
          if (c.word > unit || prefix.back() > 20 * unit)
            break;
          cells.push_back({rho, c});
          prefix.push_back(prefix.back() + product(normal, c.word));
        }
        if (int(cells.size()) < count - skipped)
          break;
        sum = prefix[count - skipped] + skipped * product(normal, 1);
      }
      const auto debit = product(weight, sum);
      const auto credit = product(weighted, unit + up(rates[1][j], 32));
      if (!best.level || credit + debit < best.main + best.error)
        best = {j, credit, debit};
    }
    if (!best.level) {
      std::cerr << "no available level in bin " << i << '\n';
      return 4;
    }
    if (out.is_open()) {
      const int count = (best.level + 3) / 4 - 2,
                n = std::max(0, count - first);
      if (geometric) {
        const auto &last = cells[n - 1];
        write_little(out, best.level, 2);
        write_little(out, last.rho, 6);
        write_little(out, last.choice.word, 8);
        write_little(out, 8 * last.choice.length + last.choice.method, 2);
        write_little(out, best.main, 8);
        write_little(out, best.error, 8);
      } else {
        write_little(out, best.level, 2);
        write_little(out, n, 2);
        write_little(out, best.main, 8);
        write_little(out, best.error, 8);
        for (int j = 0; j < n; ++j) {
          const auto &c = cells[j];
          write_little(out, c.rho, 6);
          write_little(out, c.choice.word, 8);
          write_little(out, 8 * c.choice.length + c.choice.method, 2);
        }
      }
    }
    all_main += best.main;
    all_error += best.error;
  }
  std::cout << h << ' ' << z << ' ' << Y << ' ' << all_main << ' ' << all_error
            << '\n';
}
