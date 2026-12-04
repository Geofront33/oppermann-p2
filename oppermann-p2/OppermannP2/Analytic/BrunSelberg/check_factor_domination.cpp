#include "arithmetic/truncated_rectangle.hpp"
#include <iostream>

int main() {
  using namespace prime_axis_rectangle;
  const Grid grid;
  // Floor lower bounds on 1000 times the exact rational Selberg denominator at D = 2^d.
  constexpr int denominator_milli[] = {1000, 2000, 2500, 3416, 4141, 4765,
                                       5450, 6172, 6878, 7577, 8265};
  constexpr int limit = 4096;
  for (int b = 1; b <= limit; ++b) {
    const i64 old_count = std::min(Q, ceildiv(200 * i128(Q), 69*b));
    const i64 old_pos = std::min(ceildiv(4 * i128(Q), 15), scale(old_count, 385, 1000));
    const i64 old_neg = std::min(ceildiv(4 * i128(Q), 3),
        power_upper(grid, -b, 8) + ceildiv(1600 * i128(Q), 207*b));
    i64 pos = ceildiv(2 * i128(Q), 15);
    i64 neg = ceildiv(2 * i128(Q), 3);
    for (int d = 1; 2*d <= b; ++d) {
      i64 alpha = ceildiv(100 * i128(Q), 69*d);
      if (d < int(std::size(denominator_milli)))
        alpha = std::min(alpha, ceildiv(1000 * i128(Q), denominator_milli[d]));
      pos = std::min(pos, scale(alpha, 4, 15) + scale(power_upper(grid, 2*d-b, 1), 385, 1000));
      if (2*d < b)
        neg = std::min(neg, scale(alpha, 4, 3) + 2 * power_upper(grid, 2*d-b, 2));
    }
    if (pos > old_pos || neg > old_neg) {
      std::cerr << "failed at " << b << ": " << pos << " >? " << old_pos
                << ", " << neg << " >? " << old_neg << '\n';
      return 1;
    }
  }
  std::cout << "Both replacement factors are at most the existing rounded factors for 1 <= b <= "
            << limit << ".\n";
}
