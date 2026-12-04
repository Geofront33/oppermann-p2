#include "dyadic_adaptive_model.hpp"

#include <iostream>

int main() {
  constexpr int max_level = 1800;
  dyadic_adaptive::AdaptiveModel model(max_level + 1, 0, 16);
  for (int cutoff = 212; cutoff <= 430; ++cutoff) {
    model.extend(cutoff);
    std::cout << cutoff;
    for (int level = 0; level <= max_level; ++level) {
      std::cout << ' ' << model.error(0, level);
    }
    std::cout << '\n';
  }
}
