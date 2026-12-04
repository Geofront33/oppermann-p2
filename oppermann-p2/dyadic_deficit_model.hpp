#pragma once

#include "dyadic_adaptive_model.hpp"

namespace dyadic_adaptive {
// Bounds the same unsigned supports, with two exponential weights for the
// difference between the integer score and the logarithm of a divisor.
class DeficitSupportModel : public AdaptiveModel {
    std::array<std::vector<RosserState>, 2> weighted;
    RosserState work;

    Poly weighted_coefficients(int score, const Coeff &ordinary, int exponent) const {
        I mass;
        if (score <= 88) {
            W numerator = 0;
            for (I p : primes.at(score)) {
                numerator += exponent == 2 ? W(p) : W(p) * p * p;
            }
            if (exponent == 2) {
                mass = ceilq(S * numerator, W(1) << (score / 2));
                if (score % 2) {
                    const W square = W(mass) * mass;
                    mass = prime_axis_rectangle::root_upper((square + 1) / 2);
                }
            } else {
                mass = score >= 48 ? ceilq(numerator, W(1) << (score - 48))
                                   : checked(numerator << (48 - score));
            }
        } else {
            const I log_floor = 69 * (score - 1) / 400;
            const W fifth = W(log_floor) * log_floor * log_floor * log_floor * log_floor;
            const int integral_constant = exponent == 2 ? 147 : 125;
            mass = ceilq(W(integral_constant) * S, 1000 * log_floor)
                + ceilq(W(3026) * S, 10 * fifth);
        }

        Poly coefficient{};
        coefficient[0] = S;
        for (int t = 1; t <= degree; ++t) {
            coefficient[t] = std::min(ordinary.ell[t],
                ceilq(W(coefficient[t - 1]) * mass, W(t) * S));
        }
        return coefficient;
    }

    void update_support(int score, const Coeff &ordinary, int index) {
        const Poly coefficient = weighted_coefficients(score, ordinary, 2 * (index + 1));
        for (auto &entry : weighted[index]) {
            for (int sign = 0; sign < 2; ++sign) {
                for (int level = 0; level < static_cast<int>(entry[sign].size()); ++level) {
                    I sum = 0;
                    const int order = orders[sign][level];
                    for (int t = 0; t <= order; ++t) {
                        add(sum, mul(coefficient[t], entry[(sign + t) % 2][level - t * score]));
                    }
                    work[sign][level] = sum;
                }
            }
            entry.swap(work);
        }
    }

public:
    DeficitSupportModel(int size, int penalty, int focus)
        : AdaptiveModel(size, penalty, focus), work(current) {
        const Grid grid_values;
        for (int index = 0; index < 2; ++index) {
            weighted[index].assign(depth, current);
            for (int slack = 1; slack <= depth; ++slack) {
                for (int level = 0; level < size && level <= 4 * slack; ++level) {
                    const I factor = grid_values.upper(-grid * (index + 1) * level / 2);
                    for (int sign = 0; sign < 2; ++sign) {
                        weighted[index][slack - 1][sign][level] =
                            product(profile[slack - 1][sign][level], factor);
                    }
                }
            }
        }
    }

    void extend(int score) {
        require(score >= highest);
        while (highest < score) {
            ++highest;
            const Coeff ordinary = marked_coeff(highest, primes);
            if (ordinary.ell[1] == 0) {
                continue;
            }
            AdaptiveModel::update(highest, ordinary);
            for (int index = 0; index < 2; ++index) {
                update_support(highest, ordinary, index);
            }
        }
    }

    I fullDeficitDensity(int sign, int level, int slack) const {
        require(slack >= 1 && slack <= depth);
        return checked(std::min(W(profile[slack - 1][sign][level]),
                                W(weighted[1][slack - 1][sign][level]) << (4 * slack)));
    }

    std::pair<I, int> densityCertificate(int sign, int level, int slack) const {
        require(slack >= 1 && slack <= depth);
        W bound = profile[slack - 1][sign][level];
        int source = 0;
        for (int index = 0; index < 2; ++index) {
            const W weighted_bound =
                W(weighted[index][slack - 1][sign][level]) << (2 * (index + 1) * slack);
            if (weighted_bound < bound) {
                bound = weighted_bound;
                source = index + 1;
            }
        }
        return {checked(bound), source};
    }

    I density(int sign, int level, int slack) const {
        return densityCertificate(sign, level, slack).first;
    }
};
} // namespace dyadic_adaptive
