#ifdef OP_WEIGHTED_SUPPORT
#include "dyadic_deficit_model.hpp"
using SieveModel = dyadic_adaptive::DeficitSupportModel;
#else
#include "dyadic_adaptive_model.hpp"
using SieveModel = dyadic_adaptive::AdaptiveModel;
#endif

#include <algorithm>
#include <array>
#include <iostream>
#include <limits>
#include <optional>
#include <string_view>
#include <vector>

namespace {
constexpr int first_score = 160;
constexpr int top_score = 430;
constexpr int max_level = 1800;
constexpr int profile_depth = SieveModel::depth;
constexpr i64 ratio_numerator = 27 * 27 * 27 * 27;
constexpr i64 ratio_denominator = ratio_numerator + 11;

struct LowerBound {
    i64 error;
    std::array<I, profile_depth> densities;
    std::array<int, profile_depth> sources;
};

struct PairChoice {
    i64 mass = 0;
    int level = 0;
    int penalty = 0;
    i64 error = 0;
    i64 spatial = 0;
};

using ProfileTable = std::vector<std::vector<LowerBound>>;

ProfileTable build_profiles(int penalty, int cutoff_top) {
    SieveModel model(max_level + 1, penalty, 16);
    ProfileTable table(cutoff_top + 1);
    for (int cutoff = first_score; cutoff <= cutoff_top; ++cutoff) {
        model.extend(cutoff);
        auto &row = table[cutoff];
        for (int level = 0; level <= max_level; level += 8) {
            LowerBound bound{model.error(0, level), {}, {}};
            for (int i = 0; i < profile_depth; ++i) {
#ifdef OP_WEIGHTED_SUPPORT
                const auto [density, source] = model.densityCertificate(0, level, i + 1);
                bound.densities[i] = density;
                bound.sources[i] = source;
#else
                bound.densities[i] = model.density(0, level, i + 1);
#endif
            }
            row.push_back(bound);
        }
    }
    return table;
}

i64 root(i64 value) {
    return prime_axis_rectangle::root_upper(i128(unit) * value);
}

i64 prime_density(int bit) {
    return up(i128(1001) * unit, 690 * bit);
}

std::optional<i64> rectangle(const Grid &grid, int a, int p, int t, i64 rho, i64 tau,
                             bool prime_expanded, bool locate_primes) {
    const int e = p + t;
    const int u = 32 * e - 16 * p - 4 * a;
    const int v = 32 * e - 16 * t - 3 * a;
    const int w = 32 * e - 5 * a;
    if (std::max({u, v, w}) > 128) {
        return {};
    }
    const i64 diagonal = up(i128(255) * power(grid, u, 32), 100);
    const i64 positive = up(i128(66) * power(grid, v, 32), 10);
    const i64 negative = up(i128(2782) * power(grid, w, 32), 100);
    const i64 density_root = root(rho);
    const bool refine_moments = prime_expanded && locate_primes;
    const i64 modes = (refine_moments ? up(i128(77) * diagonal, 100) : diagonal)
        + product(density_root, refine_moments ? up(i128(62) * positive, 100) : positive)
        + product(root(density_root), refine_moments ? up(i128(71) * negative, 100) : negative);
    const i64 bound = product(root(product(rho, tau)), modes);
    return !prime_expanded && locate_primes ? up(i128(77) * bound, 100) : bound;
}

std::optional<i64> prefix_price(const Grid &grid, int a, int p, int t, i64 rho, i64 tau,
                                bool locate_primes) {
    constexpr i64 unavailable = std::numeric_limits<i64>::max() / 4;
    const auto left = rectangle(grid, a, p, t, rho, tau, true, locate_primes);
    const auto right = rectangle(grid, a, t, p, tau, rho, false, locate_primes);
    if (!left && !right) {
        return {};
    }
    if (locate_primes) {
        return std::min(left ? up(i128(867) * *left, 1000) : unavailable,
                        right.value_or(unavailable));
    }
    return up(i128(4) * std::min(left.value_or(unavailable), right.value_or(unavailable)), 5);
}

std::vector<i64> cumulative_mass(bool sharp) {
    std::vector<i64> mass(4001);
    for (int score = first_score + 1; score < int(mass.size()); ++score) {
        const i64 v = score - 1;
        const i64 log_lower = 69 * v / 400;
        const i64 fifth_power = log_lower * log_lower * log_lower * log_lower * log_lower;
        const i64 error = sharp
            ? (v < 252 ? up(i128(5) * unit, log_lower * (i64{1} << 23))
                       : up(i128(4) * unit, fifth_power))
            : up(i128(650) * unit, fifth_power);
        const i64 cell = unit / v - up(unit, 2 * v * v) - error;
        mass[score] = mass[score - 1] + std::max<i64>(0, cell);
    }
    return mass;
}

std::optional<i64> product_bits(const Grid &grid, int a, int p, int bit, i64 rho, i64 tau,
                                bool locate_primes) {
    const i64 half = up(tau, 2);
    constexpr i64 unavailable = std::numeric_limits<i64>::max() / 4;
    const i64 left_low = rectangle(grid, a, p, bit, rho, tau, true, locate_primes).value_or(unavailable);
    const i64 left_high = rectangle(grid, a, p, bit + 1, rho, half, true, locate_primes).value_or(unavailable);
    const i64 right_low = rectangle(grid, a, bit, p, tau, rho, false, locate_primes).value_or(unavailable);
    const i64 right_high = rectangle(grid, a, bit + 1, p, half, rho, false, locate_primes).value_or(unavailable);
    const i64 low = std::min(left_low, right_low), high = std::min(left_high, right_high);
    if (low == unavailable || high == unavailable) {
        return {};
    }
    i64 best = low + high;
    if (left_low < unavailable && left_high < unavailable) {
        const i64 occupancy = locate_primes ? 72 * 867 : 72 * 1000;
        best = std::min(best, up(i128(occupancy) * (left_low + left_high), 100000));
    }
    if (right_low < unavailable && right_high < unavailable) {
        best = std::min(best, up(i128(72) * (right_low + right_high), 100));
    }
    return locate_primes ? best : up(i128(4) * best, 5);
}

std::optional<i64> priced_tail(const Grid &grid, int a, int p, int q, int level,
                               i64 rho, i64 tau, LowerBound const &bound, bool locate_primes) {
    const i64 squarefree = up(i128(623) * unit, 1000);
    i64 cost = 0;
    for (int k = 1; k <= profile_depth; ++k) {
        const i64 density = static_cast<i64>(std::min<I>(squarefree, bound.densities[k - 1]));
        if (density == 0) {
            continue;
        }
        const int bit = q + level / 4 - k;
        const i64 extent = product(tau, density);
        const auto both = product_bits(grid, a, p, bit, rho, extent, locate_primes);
        if (!both) {
            return {};
        }
        cost += *both;
    }
    return cost;
}

PairChoice best_mass(const Grid &grid, int a, int p, int q, int cutoff,
              i64 norm, i64 harmonic, const std::array<ProfileTable, 2> &profiles,
              bool locate_primes, int level_top) {
    const i64 rho = prime_density(p), tau = prime_density(q);
    const int limit = std::min(level_top, 4 * (66 * a / 400 - p - q));
    PairChoice best;
    for (int level = (cutoff + 7) / 8 * 8; level <= limit; level += 8) {
        const auto prefix = prefix_price(grid, a, p, q + level / 4 - profile_depth, rho, tau, locate_primes);
        if (!prefix) {
            break;
        }
        const i64 prefix_cost = up(i128(7) * *prefix, 2);
        if (product(norm, prefix_cost) >= harmonic) {
            break;
        }
        for (int index = 0; index < static_cast<int>(profiles.size()); ++index) {
            const auto &table = profiles[index];
            const auto &bound = table[cutoff][level / 8];
            if (bound.error >= unit) {
                continue;
            }
            const i64 model = i128(harmonic) * (unit - bound.error) / unit;
            if (model <= best.mass) {
                continue;
            }
            const auto tail = priced_tail(grid, a, p, q, level, rho, tau, bound, locate_primes);
            if (tail) {
                const i64 spatial = product(norm, prefix_cost + *tail);
                if (model - spatial > best.mass) {
                    best = {model - spatial, level, 16 * index, bound.error, spatial};
                }
            }
        }
    }
    return best;
}

void dump_orders(int penalty, int width, int cutoff) {
    if ((penalty != 0 && penalty != 16 && penalty != 22) || width < 61 || width > max_level + 1 ||
        cutoff < first_score || cutoff > top_score) {
        throw std::invalid_argument("invalid adaptive order table request");
    }
    dyadic_adaptive::AdaptiveModel model(max_level + 1, penalty, 16);
    std::cout << "orders\t" << penalty << '\t' << width << '\t' << cutoff << '\n';
    for (int score = 1; score <= cutoff; ++score) {
        const auto packet = marked_coeff(score, model.primes);
        model.update(score, packet);
        std::cout << score;
        for (int sign = 0; sign < 2; ++sign) {
            std::cout << '\t';
            for (int level = 0; level < width; ++level) {
                const int order = packet.ell[1] == 0 ? -1 : model.orders[sign][level];
                std::cout << "0123456789abcdefghijklmnopqrstuv"[order + 1];
            }
        }
        std::cout << '\n';
    }
}
} // namespace

int main(int argc, char **argv) {
    if ((argc == 4 || argc == 5) && std::string_view(argv[1]) == "--orders") {
        dump_orders(std::stoi(argv[2]), std::stoi(argv[3]), argc == 5 ? std::stoi(argv[4]) : 248);
        return 0;
    }
    // The two repricing modes use levels through 624, with checked cutoffs 248 and 280.
    const bool variable = argc == 2 && std::string_view(argv[1]) == "--reprice-variable";
    const bool reprice = variable || (argc == 2 && std::string_view(argv[1]) == "--reprice-existing");
    const bool support = reprice || (argc == 2 && std::string_view(argv[1]) == "--locate-primes-support");
    const int cutoff_top = variable ? 280 : reprice ? 248 : top_score;
    const int level_top = reprice ? 624 : max_level;
    const bool certificate = support || (argc == 2 && std::string_view(argv[1]) == "--locate-primes-certificate");
    const bool locate_primes = certificate || (argc == 2 && std::string_view(argv[1]) == "--locate-primes");
    if (argc > 1 && !locate_primes) {
        throw std::invalid_argument("unknown analytic pair mode");
    }
    const Grid grid;
    const auto mass = cumulative_mass(reprice);
    const std::array profiles{build_profiles(0, cutoff_top), build_profiles(16, cutoff_top)};
    for (int a, z, y; std::cin >> a >> z >> y;) {
        if (a < 1880 || a > 2283 || z < first_score || z >= cutoff_top ||
            (variable && (z < 190 || z > 215)) || (reprice && !variable && z != 190) ||
            2 * y > a + 1 || a + 1 >= 3 * y || a + 1 > z + 2 * y) {
            throw std::invalid_argument("inadmissible pair row");
        }
        std::cout << a << ' ' << z << ' ' << y;
        const i64 norm = up(i128(62) * unit * z, 100);
        for (int p = z / 4; 4 * p < cutoff_top; ++p) {
            const int u = std::max(z, 4 * p), v = std::min(cutoff_top, 4 * p + 4);
            for (int q = p + 1; 4 * q < y; ++q) {
                const int t = std::min(y, 4 * q + 4), weight = a + 1 - y - v - t;
                if (weight <= 0) {
                    break;
                }
                const i64 harmonic = i128(mass[v] - mass[u]) * (mass[t] - mass[4 * q])
                    * z * ratio_numerator / (i128(unit) * v * ratio_denominator);
                const PairChoice chosen = best_mass(grid, a, p, q, v, norm, harmonic, profiles, locate_primes, level_top);
                const i64 credit = i128(chosen.mass) * weight / y;
                if (credit > 0) {
                    std::cout << ' ' << p << ':' << q << ':' << credit;
                    if (certificate) {
                        std::cout << ':' << v << ':' << weight << ':' << harmonic << ':'
                                  << chosen.level << ':' << chosen.penalty << ':'
                                  << chosen.error << ':' << chosen.spatial;
                        if (support) {
                            const auto &row = profiles[chosen.penalty / 16][v][chosen.level / 8];
                            const i64 squarefree = up(i128(623) * unit, 1000);
                            for (int k = 0; k < profile_depth; ++k) {
                                const bool capped = squarefree <= row.densities[k];
                                std::cout << ':' << (capped ? 3 : row.sources[k]) << ','
                                          << static_cast<i64>(capped ? squarefree : row.densities[k]);
                            }
                        }
                    }
                }
            }
        }
        std::cout << std::endl;
    }
}
