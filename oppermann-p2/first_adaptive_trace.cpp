#include "dyadic_deficit_model.hpp"

#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

namespace {
using dyadic_adaptive::AdaptiveModel;
using dyadic_adaptive::DeficitSupportModel;

constexpr int absent = -3;
constexpr int identity = -2;
constexpr int zero_lower = -1;
constexpr int source_width = 1932;
constexpr int depth = AdaptiveModel::depth;

template <typename T>
using Directions = std::array<std::vector<T>, 2>;

struct Words {
  I error = 0;
  std::array<std::array<I, depth>, 3> profiles{};
};

struct Packet {
  Coeff ordinary;
  std::array<Poly, 2> deficit;
};

// Return the exact one-prime mass word of the C++ deficit recurrence.
I deficit_mass(const PrimeGroups &groups, int score, int exponent) {
  if (score <= 88) {
    W numerator = 0;
    for (I p : groups.at(score))
      numerator += exponent == 2 ? W(p) : W(p) * p * p;
    if (exponent == 4)
      return score >= 48 ? ceilq(numerator, W(1) << (score - 48))
                         : checked(numerator << (48 - score));
    const I rounded = ceilq(S * numerator, W(1) << (score / 2));
    if (score % 2 == 0) return rounded;
    return prime_axis_rectangle::root_upper((W(rounded) * rounded + 1) / 2);
  }
  const I lo = 69 * (score - 1) / 400;
  const W fifth = W(lo) * lo * lo * lo * lo;
  return ceilq(W(exponent == 2 ? 147 : 125) * S, 1000 * lo) +
         ceilq(W(3026) * S, 10 * fifth);
}

Poly deficit_coefficients(const Coeff &ordinary, I mass) {
  Poly result{};
  result[0] = S;
  for (int t = 1; t <= degree; ++t)
    result[t] = std::min(ordinary.ell[t], ceilq(W(result[t - 1]) * mass, W(t) * S));
  return result;
}

Words seed(const AdaptiveModel &initial, const Grid &g, int sign, int level) {
  Words result;
  for (int k = 1; k <= depth; ++k) {
    const I ordinary = initial.profile.at(k - 1)[sign][level];
    result.profiles[0][k - 1] = ordinary;
    if (ordinary == 0) continue;
    for (int index = 1; index <= 2; ++index)
      result.profiles[index][k - 1] = product(ordinary, g.upper(-grid * index * level / 2));
  }
  return result;
}

Words replay(const Packet &p, const Directions<Words> &prior, int score, int sign,
             int level, int order) {
  if (order == identity) return prior[sign][level];
  Words result;
  if (order == zero_lower) {
    result.error = S;
    return result;
  }
  for (int t = 0; t <= order; ++t) {
    const auto &child = prior[(sign + t) % 2][level - t * score];
    add(result.error, mul(p.ordinary.ell[t], child.error));
    for (int k = 0; k < depth; ++k) {
      add(result.profiles[0][k], mul(p.ordinary.ell[t], child.profiles[0][k]));
      for (int index = 1; index <= 2; ++index)
        add(result.profiles[index][k], mul(p.deficit[index - 1][t], child.profiles[index][k]));
    }
  }
  add(result.error, p.ordinary.fail[order + 1]);
  result.error = mul(result.error, p.ordinary.rho);
  return result;
}

void print_profile(const char *name, const std::array<I, depth> &profile) {
  std::cout << name;
  for (I word : profile) std::cout << '\t' << word;
  std::cout << '\n';
}

void print_errors(const AdaptiveModel &m, int score, int width) {
  for (int sign = 0; sign < 2; ++sign) {
    std::cout << "checkpoint\t" << score << '\t' << sign;
    for (int j = 0; j < width; ++j) std::cout << '\t' << m.current[sign][j];
    std::cout << '\n';
  }
}

void dump_original(int v_max, int width, int penalty, int focus, int stride) {
  // The original constructor seeds profile levels through 60. Use the original
  // width even when only the first 32 slots are requested.
  AdaptiveModel actual(source_width, penalty, focus);
  std::cout << "dense\t" << v_max << '\t' << width << '\t' << penalty << '\t' << focus << '\n';
  for (int v = 1; v <= v_max; ++v) {
    const Coeff c = marked_coeff(v, actual.primes);
    actual.update(v, c);
    std::cout << "orders\t" << v;
    for (int sign = 0; sign < 2; ++sign) {
      std::cout << '\t';
      for (int j = 0; j < width; ++j) {
        const int order = c.ell[1] == 0 ? zero_lower : actual.orders[sign][j];
        require(order >= zero_lower && order < degree);
        // The Python wrapper converts these little-endian base-32 digits to
        // an ordinary decimal natural that Lean can parse without hexadecimal.
        std::cout << "0123456789abcdefghijklmnopqrstuv"[order + 1];
      }
    }
    std::cout << '\n';
    if (v == v_max || (stride > 0 && v % stride == 0)) print_errors(actual, v, width);
  }
}

} // namespace

int main(int argc, char *argv[]) {
  int a, z, y, penalty, focus, level;
  require(bool(std::cin >> a >> z >> y >> penalty >> focus >> level));
  require(a == 1956 && z == 190 && y == 955 && penalty == 22 && focus == 16);
  const int width = level + 1;
  if (argc == 2 && std::string_view(argv[1]) == "pilot") {
    require(level == 828);
    dump_original(12, 32, penalty, focus, 0);
    return 0;
  }
  if (argc == 3 && std::string_view(argv[1]) == "dense") {
    require(level == 828 || level == 832);
    const int stride = std::stoi(argv[2]);
    require(0 <= stride && stride <= z);
    dump_original(z, width, penalty, focus, stride);
    return 0;
  }
  require(argc == 1 && level == 828);
  AdaptiveModel actual(source_width, penalty, focus);
  DeficitSupportModel actual_deficit(source_width, penalty, focus);
  const Grid g;
  Directions<Words> prior{std::vector<Words>(width), std::vector<Words>(width)};
  Directions<Words> next = prior;
  for (int sign = 0; sign < 2; ++sign)
    for (int j = 0; j < width; ++j)
      prior[sign][j] = seed(actual, g, sign, j);

  const Directions<std::int8_t> missing{std::vector<std::int8_t>(width, absent),
                                         std::vector<std::int8_t>(width, absent)};
  std::vector<Directions<std::int8_t>> orders(z + 1, missing);
  const Directions<bool> unmarked{std::vector<bool>(width), std::vector<bool>(width)};
  std::vector<Directions<bool>> needed(z + 1, unmarked);
  std::vector<Packet> packets(z + 1);
  for (int score = 1; score <= z; ++score) {
    auto &p = packets[score];
    p.ordinary = marked_coeff(score, actual.primes);
    const bool empty = p.ordinary.ell[1] == 0;
    if (!empty) {
      actual.update(score, p.ordinary);
      for (int index = 0; index < 2; ++index)
        p.deficit[index] = deficit_coefficients(
            p.ordinary, deficit_mass(actual.primes, score, 2 * (index + 1)));
    }
    for (int sign = 0; sign < 2; ++sign)
      for (int j = 0; j < width; ++j)
        orders[score][sign][j] = empty ? identity : actual.orders[sign][j];
  }
  actual_deficit.extend(z);

  needed[z][1][level] = true;
  int total = 0, identities = 0, sentinels = 0, largest = 0;
  for (int score = z; score > 0; --score) {
    for (int sign = 0; sign < 2; ++sign) {
      for (int j = 0; j < width; ++j) {
        if (!needed[score][sign][j]) {
          orders[score][sign][j] = absent;
          continue;
        }
        ++total;
        const int order = orders[score][sign][j];
        if (order == identity) {
          require(packets[score].ordinary.ell[1] == 0);
          ++identities;
          needed[score - 1][sign][j] = true;
          continue;
        }
        require(packets[score].ordinary.ell[1] != 0);
        if (order == zero_lower) {
          require(sign == 0);
          ++sentinels;
          continue;
        }
        require(order >= 0 && order < degree && order * score <= j && (order + 1) % 2 == sign);
        largest = std::max(largest, order);
        for (int t = 0; t <= order; ++t)
          needed[score - 1][(sign + t) % 2][j - t * score] = true;
      }
    }
  }

  int seeds = 0;
  for (const auto &sign : needed[0])
    seeds += std::count(sign.begin(), sign.end(), true);
  for (int score = 1; score <= z; ++score) {
    for (int sign = 0; sign < 2; ++sign) {
      for (int j = 0; j < width; ++j) {
        const int order = orders[score][sign][j];
        if (order == absent) continue;
        if (order == identity) require(needed[score - 1][sign][j]);
        if (order >= 0)
          for (int t = 0; t <= order; ++t)
            require(needed[score - 1][(sign + t) % 2][j - t * score]);
        next[sign][j] = replay(packets[score], prior, score, sign, j, order);
      }
    }
    prior.swap(next);
  }

  const Words &terminal = prior[1][level];
  const I error = ceilq(terminal.error, 32);
  require(terminal.error == actual.current[1][level]);
  require(error == actual.error(1, level) && error == actual_deficit.error(1, level));
  std::array<I, depth> density{};
  for (int k = 1; k <= depth; ++k) {
    require(terminal.profiles[0][k - 1] == actual.density(1, level, k));
    density[k - 1] = checked(std::min({W(terminal.profiles[0][k - 1]),
        W(terminal.profiles[1][k - 1]) << (2 * k), W(terminal.profiles[2][k - 1]) << (4 * k)}));
    require(density[k - 1] == actual_deficit.density(1, level, k));
  }

  std::cout << "cell\t" << a << '\t' << z << '\t' << y << '\t' << penalty << '\t' << focus
            << "\t1\t" << level << '\n';
  std::cout << "audit\t" << total << '\t' << identities << '\t' << sentinels << '\t'
            << seeds << '\t' << largest << '\n';
  std::cout << "identity_scores";
  for (int score = 1; score <= z; ++score)
    if (packets[score].ordinary.ell[1] == 0) std::cout << '\t' << score;
  std::cout << '\n';
  std::cout << "error\t" << terminal.error << '\t' << error << '\n';
  print_profile("ordinary", terminal.profiles[0]);
  print_profile("deficit_half", terminal.profiles[1]);
  print_profile("deficit_one", terminal.profiles[2]);
  print_profile("density", density);

  // A run stores consecutive reachable levels with the same ordinary order.
  // Identity layers are implicit in their zero first coefficient.
  for (int score = 1; score <= z; ++score) {
    if (packets[score].ordinary.ell[1] == 0) continue;
    for (int sign = 0; sign < 2; ++sign) {
      for (int lo = 0; lo < width;) {
        const int order = orders[score][sign][lo];
        if (order == absent) {
          ++lo;
          continue;
        }
        int hi = lo + 1;
        while (hi < width && orders[score][sign][hi] == order) ++hi;
        std::cout << "run\t" << score << '\t' << sign << '\t' << lo << '\t' << hi << '\t'
                  << order << '\n';
        lo = hi;
      }
    }
  }
}
