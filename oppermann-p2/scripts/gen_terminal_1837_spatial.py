#!/usr/bin/env python3
"""Choose D6 or D7 for each marked bit and generate exact outward power words."""

import argparse
from functools import cache
from math import hypot, inf, isqrt, sqrt
from pathlib import Path
from struct import unpack


Q = 2**43


def upper_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


@cache
def power_word(numerator, denominator):
    """Smallest w >= Q*2**(numerator/denominator), by integer comparison."""
    if numerator >= 0:
        target = Q**denominator << numerator
    else:
        target = upper_div(Q**denominator, 2 ** -numerator)
    lower, upper = 0, 1 << upper_div(target.bit_length(), denominator)
    while lower + 1 < upper:
        mid = (lower + upper) // 2
        if mid**denominator < target:
            lower = mid
        else:
            upper = mid
    return upper


def root_word(value):
    radicand = value * Q
    root = isqrt(radicand)
    return root + (root * root < radicand)


def product(x, y):
    return upper_div(x * y, Q)


def fraction(x, y):
    return upper_div(Q * x, y)


def approximate_power(exponent):
    return inf if exponent > 1010 else 2**exponent


def exponents(score, p, t, shift):
    return (8*(p+t)-4*shift-score,
            32*(p+t)-16*t+8*shift-8*p-3*score,
            32*(p+t)+8*p-8*shift-5*score)


def rank_choice(score, i, last, first, rho, tau):
    candidates = []
    for on_prime, (p, t, density) in enumerate(((last, i, tau), (i, last, rho))):
        u, v, w = exponents(score, p, t, p)
        candidates.append((4*(2.55*approximate_power(u/8) + 6.60*sqrt(density)*approximate_power(v/32)
                              + 27.82*density**0.25*approximate_power(w/32)), on_prime, p))
        for shift in range(1, (p if on_prime else min(p, first)) + 1):
            u, v, w = exponents(score, p, t, shift)
            positive = 4/15
            negative = 4/3
            if on_prime:
                positive = min(positive, 0.385*min(1, 200/(69*shift)))
                negative = min(negative, 2**(-shift/8) + 1600/(207*shift))
            d = 2.55*approximate_power(u/8)
            e = 9.72*sqrt(positive)*approximate_power(v/32)
            f = 26.20*sqrt(negative)*approximate_power(w/32)
            estimate = sqrt(1+2**(shift-p))*hypot(d, e, f)
            candidates.append(((4 if on_prime else 6)*estimate, 2+on_prime, shift))
    return min(candidates)[1:]


def exact_row(i, level, height=1837, cutoff=742, mark=3626):
    first = max(0, height//2+1-(i+22))
    last = (level+3)//4-3
    rho = fraction(1001, 690*i)
    tau = fraction(623, 1000) if first >= 15 else Q
    mode, shift = rank_choice(4*height, i, last, first, rho/Q, tau/Q)
    on_prime = mode % 2 == 1
    p, t, density = (i, last, rho) if on_prime else (last, i, tau)
    u, v, w = exponents(4*height, p, t, shift)
    d0, d1, d2, length = (power_word(u, 8), power_word(v, 32),
                          power_word(w, 32), power_word(shift-p, 1))
    lag = power_word(-shift, 8) if mode == 3 else 0
    outer = root_word(product(rho, tau))
    if mode < 2:
        factor = root_word(density)
        price = product(outer, upper_div(d0*255, 100)
                        + product(factor, upper_div(d1*66, 10))
                        + product(root_word(factor), upper_div(d2*2782, 100)))
    else:
        positive = fraction(4, 15)
        negative = fraction(4, 3)
        if on_prime:
            positive = min(positive, upper_div(min(Q, fraction(200, 69*shift))*385, 1000))
            negative = min(negative, lag+fraction(1600, 207*shift))
        d = upper_div(d0*255, 100)
        e = upper_div(product(root_word(positive), d1)*972, 100)
        f = upper_div(product(root_word(negative), d2)*2620, 100)
        sum_squares = d*d+e*e+f*f
        norm = isqrt(sum_squares)
        norm += norm*norm < sum_squares
        price = product(outer, product(root_word(Q+length), norm))
    norm = fraction(248*cutoff, 400)
    weight = fraction(mark-max(cutoff, 4*i), mark)
    early = 1 if height % 2 else 2
    charge = product(weight, first*product(norm, early)+(6 if mode == 2 else 4)*product(norm, price))
    return (mode, shift, d0, d1, d2, length, lag), charge


def main():
    project = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--height", type=int, default=1837)
    parser.add_argument("--cutoff", type=int, default=742)
    parser.add_argument("--mark", type=int, default=3626)
    parser.add_argument("--levels", type=Path)
    args = parser.parse_args()
    source = args.levels or project / "data" / f"terminal-{args.height}.levels"
    start = args.cutoff // 4
    stop = (args.mark + 3) // 4 - 21
    count = stop - start
    levels = unpack(f"<{count}H", source.read_bytes())
    rows, charges = zip(*(exact_row(i, level, args.height, args.cutoff, args.mark)
                          for i, level in enumerate(levels, start)))
    args.output.write_text("".join("\t".join(map(str, row))+"\n" for row in rows))
    print(f"{len(rows)} rows, total {sum(charges)}, maximum {max(charges)}")


if __name__ == "__main__":
    main()
