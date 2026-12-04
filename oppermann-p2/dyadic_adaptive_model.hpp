#pragma once
#include "arithmetic/marked.hpp"

namespace dyadic_adaptive {
struct AdaptiveModel {
  const int penalty, focus;
  PrimeGroups primes = small_primes();
  RosserState current, next;
  RosserState cost_next;
  std::vector<RosserState> profile;
  std::array<std::vector<int>, 2> orders;
  static constexpr int depth = 15;
  int highest = 0;
  AdaptiveModel(int size, int penalty_, int focus_)
      : penalty(penalty_), focus(focus_), current{std::vector<I>(size), std::vector<I>(size)},
        next(current), cost_next(current), orders{std::vector<int>(size), std::vector<int>(size)} {
    Grid g;
    profile.assign(depth + 1, current);
    // The final profile ranks order choices. The other profiles certify support.
    for (int j = 0; j < size; ++j)
      profile[depth][0][j] = profile[depth][1][j] = g.upper(-focus * j);
    for (int slack = 1; slack <= depth; ++slack)
      for (int j = 0; j <= 4 * slack; ++j)
        profile[slack - 1][0][j] = profile[slack - 1][1][j] =
            (4 * slack - j >= 4 ? 2 * unit : g.upper(grid * slack - 32 * j));
  }
  void update(int v, const Coeff &c) {
    if (c.ell[1] == 0) return;
    const int size = current[0].size();
    for (int sign = 0; sign <= 1; ++sign) {
      for (int j = 0; j < size; ++j) {
        const int range = std::min(degree - 1, j / v);
        I cost = current[sign][j];
        I ranking_profile = profile[depth][sign][j];
        // The lower polynomial can always be replaced by zero, with error 1.
        I best_error = S;
        W best_rank = sign ? (W(1) << 127) : W(S) * 16;
        int choice = -1;
        for (int order = 0; order <= range; ++order) {
          if (order > 0) {
            const int child_sign = (sign + order) % 2;
            const int child_level = j - order * v;
            add(cost, mul(c.ell[order], current[child_sign][child_level]));
            add(ranking_profile, mul(c.ell[order], profile[depth][child_sign][child_level]));
          }
          if ((order + 1) % 2 != sign) continue;
          const I bound = mul(checked(W(cost) + c.fail[order + 1]), c.rho);
          const W rank = W(bound) * 16 + W(32) * penalty * ranking_profile;
          if (rank < best_rank) {
            best_error = bound;
            best_rank = rank;
            choice = order;
          }
        }
        next[sign][j] = best_error;
        orders[sign][j] = choice;
      }
    }
    current.swap(next);
    for (auto &prof : profile) {
      for (int sign = 0; sign <= 1; ++sign)
        for (int j = 0; j < size; ++j) {
          const int order = orders[sign][j];
          I sum = 0;
          for (int t = 0; t <= order; ++t)
            add(sum, mul(c.ell[t], prof[(sign + t) % 2][j - t * v]));
          cost_next[sign][j] = sum;
        }
      prof.swap(cost_next);
    }
  }
  void extend(int score) {
    require(score >= highest);
    while (highest < score) {
      ++highest;
      update(highest, marked_coeff(highest, primes));
    }
  }
  i64 error(int sign, int level) const {
    return up(current[sign].at(level), 32);
  }
  I density(int sign, int level, int slack) const {
    return profile.at(slack - 1)[sign].at(level);
  }
};

} // namespace dyadic_adaptive
