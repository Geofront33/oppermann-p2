#pragma once
#include "triangle_sieve.hpp"
#include <algorithm>
#include <array>
#include <fstream>
#include <stdexcept>
#include <vector>

// Normalized positive and negative upper bounds certified in
// GreavesFullWheelSeed.lean. The corner file is little endian.
struct CertifiedWheel {
  static constexpr int period = 2310;
  static constexpr int cells = period * 128;

  std::vector<i64> low, high;

  explicit CertifiedWheel(const char* path) : low(cells + 1), high(cells + 1) {
    std::vector<std::array<i64, 2>> nodes(2 * period + 2);
    std::ifstream input(path, std::ios::binary);
    for (auto& node : nodes) {
      for (auto& limit : node) {
        limit = 0;
        for (int b = 0; b < 4; ++b) {
          const int byte = input.get();
          if (byte < 0) throw std::runtime_error("incomplete wheel corner file");
          limit += i64(byte) << (8 * b);
        }
      }
    }
    if (input.peek() != std::char_traits<char>::eof())
      throw std::runtime_error("unexpected trailing wheel data");

    constexpr i64 den = 16LL * period * period * period;
    constexpr i64 density = 16LL * 480 * period * period;
    low[cells] = i64(i128(Q) * (density - 19545600) / den);
    high[cells] = ceildiv(i128(Q) * (density + 19515360), den);
    for (int j = cells - 1; j >= 1; --j) {
      const int k = j / 64, r = j % 64;
      const i64 upper = (63-r)*nodes[k][1] + (r+1)*nodes[k+1][1];
      const i64 lower = (64-r)*nodes[k][0] + r*nodes[k+1][0];
      low[j] = std::min(low[j+1], i64(i128(Q)*128*lower/(i64(j+1)*(j+1))));
      high[j] = std::max(high[j+1], ceildiv(i128(Q)*128*upper, i64(j)*j));
    }
  }

  // The score grid used by the paper has 0 < x <= 32 Q.
  std::pair<i64, i64> bounds(i64 x) const {
    if (x <= 0 || x > 32*Q) throw std::invalid_argument("wheel score out of range");
    const i64 j = 64*Q/x;
    if (j >= 1 && j < cells) return {high[j], -low[j]};
    const i128 density = 16*i128(480)*Q*Q;
    const i64 den = 16LL*period*Q;
    return {ceildiv(density + 4*i128(19515360)*x*x, den),
            ceildiv(-density + 4*i128(19545600)*x*x, den)};
  }
};
