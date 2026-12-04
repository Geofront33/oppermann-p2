// Candidate extrema for the doubled centre/radius mesh of a coprime wheel.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
  if (argc != 3) return 2;
  const int w = std::stoi(argv[1]);
  if (w <= 0 || w > 2310) throw std::invalid_argument("unsupported wheel");
  const int len = 2*w+2;
  std::vector<unsigned> population(len), height(len);
  auto hit = [w](int x) {
    if (x%2 != 0) return 0;
    int r = x/2;
    return static_cast<int>(-w <= r && r < 2*w && std::gcd(r, w) == 1);
  };
  for (int c = 0; c < len; ++c) population[c] = hit(c);
  std::ofstream out(argv[2], std::ios::binary);
  for (int a = 0; a < len; ++a) {
    auto bound = std::minmax_element(height.begin(), height.end());
    for (auto value : std::array<unsigned,2>{*bound.first,*bound.second})
      for (int k=0; k<4; ++k) out.put(static_cast<char>((value>>(8*k))&255));
    for (int c = 0; c < len; ++c) {
      height[c] += population[c];
      population[c] += hit(c-a-1)+hit(c+a+1);
    }
  }
  if (!out) throw std::runtime_error("could not write corner bounds");
}
