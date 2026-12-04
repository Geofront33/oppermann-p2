"""Regenerate the exact spatial words for the 171 early markers in the second and third D9 cells."""

import argparse
from functools import cache
from math import isqrt
from pathlib import Path


PROJECT = Path(__file__).resolve().parent
Q = 2**43
Z = 190
CELLS = {2: (1957, 956, "second"), 3: (1958, 957, "third")}
NORM = (248 * Z * Q + 399) // 400


def ceil(n, d):
    return (n + d - 1) // d


def product(a, b):
    return ceil(a * b, Q)


def fraction(a, b):
    return ceil(a * Q, b)


def scale(a, b, d):
    return ceil(a * b, d)


def sqrt_up(x):
    floor = isqrt(x)
    return floor + (floor * floor < x)


def sqrt_word(x):
    return sqrt_up(x * Q)


@cache
def power(numer, denom):
    """Ceiling of Q * 2**(numer / denom) for a power-of-two denominator."""
    expo = numer + 43 * denom
    if expo <= 0:
        return 1
    target = 1 << expo
    floor = target
    for _ in range(denom.bit_length() - 1):
        floor = isqrt(floor)
    return floor + (floor**denom < target)


def rectangle(i, r, rho, method, lag, height, power_word=power, *, d7_density=None,
              tight_prime_norm=False, separate_d7_modes=False):
    tight = (tight_prime_norm or separate_d7_modes) and method in (3, 4)
    prime = fraction(989989, 690000*i) if tight else fraction(1001, 690*i)
    if method == 0:
        exponent = 8 * (i + r) - height
        linear, square = power_word(exponent, 8), power_word(exponent, 4)
        word = product(product(prime, rho), min(linear, scale(square, 152, 99)))
        return (rho, method, 0, linear, square, 0, 0, 0, word)

    p, t = (r, i) if method in (1, 3) else (i, r)
    j = p if method in (1, 2) else lag
    d0 = power_word(8 * (p + t) - 4 * j - height, 8)
    d1 = power_word(32 * (p + t) - 16 * t + 8 * j - 8 * p - 3 * height, 32)
    d2 = power_word(32 * (p + t) + 8 * p - 8 * j - 5 * height, 32)
    length_ratio = power_word(j - p, 1)
    modulus = min(rho, fraction(365, 1000)) if r >= 15 else rho
    norm = sqrt_word(product(prime, modulus))
    neg = 0
    if method in (1, 2):
        root = sqrt_word(rho if method == 1 else prime)
        terms = scale(d0, 255, 100) + product(root, scale(d1, 66, 10))
        terms += product(sqrt_word(root), scale(d2, 2782, 100))
        word = scale(product(norm, terms), 80, 100)
    else:
        pos_density, neg_density = fraction(4, 15), fraction(4, 3)
        if method == 4:
            pos_density = min(pos_density, scale(min(Q, fraction(200, 69 * j)), 385, 1000))
            neg = power_word(-j, 8)
            neg_density = min(neg_density, neg + fraction(1600, 207 * j))
        if d7_density is not None:
            pos_density, neg_density = d7_density(method, j)
        terms = [
            scale(d0, 255, 100),
            scale(product(sqrt_word(pos_density), d1), 972, 100),
            scale(product(sqrt_word(neg_density), d2), 2620, 100),
        ]
        radius = product(sqrt_word(Q + length_ratio), sqrt_up(sum(x * x for x in terms)))
        word = scale(product(norm, radius), 77, 100)
        if separate_d7_modes:
            word = scale(word, 973, 1000)
    return (rho, method, j, d0, d1, d2, length_ratio, neg, word)


def choices(i, r, method, lag):
    yield (0, 0)
    yield (1, r)
    yield (2, i)
    if method == 3:
        for j in range(max(0, lag - 3), min(r, lag + 3) + 1):
            yield (3, j)
    if method == 4:
        for j in range(max(1, lag - 3), min(i, lag + 3) + 1):
            yield (4, j)


def replay(cell=2):
    height, y, _ = CELLS[cell]
    data = PROJECT / "data"
    patches = {}
    for line in (data / "first-d9-slack3.tsv").read_text().splitlines():
        i, r, rho, method, lag, *_ = map(int, line.split())
        patches[i, r] = rho, method, lag
    rows = []
    cells = []
    total = 0
    for line in (data / "first-d9-weighted-cells.tsv").read_text().splitlines():
        kind, *fields = line.split()
        i, *fields = map(int, fields)
        if i >= 218:
            break
        if kind == "cell":
            r, rho, method, lag, *_ = fields
            rho, method, lag = patches.get((i, r), (rho, method, lag))
            winner = min((rectangle(i, r, rho, m, j, height) for m, j in choices(i, r, method, lag)),
                         key=lambda cell: (cell[-1], cell[1], cell[2]))
            cells.append((r, winner[-1]))
            rows.append(("cell", i, r, *winner))
        elif kind == "column":
            level, end, early, _, _ = fields
            if [r for r, _ in cells] != list(range(early, end)):
                raise ValueError(f"nonconsecutive modulus cells at marker {i}")
            cost = early * product(NORM, 1) + sum(product(NORM, w) for _, w in cells)
            spatial = product(fraction(y - max(Z, 4 * i), y), cost)
            rows.append(("column", i, level, end, early, 0, spatial))
            total += spatial
            cells.clear()
        else:
            raise ValueError(f"unknown row type {kind}")
    if cells:
        raise ValueError("unclosed column")
    return "\n".join("\t".join(map(str, row)) for row in rows) + "\n", total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cell", type=int, choices=CELLS, default=2)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    trace, total = replay(args.cell)
    _, _, label = CELLS[args.cell]
    output = args.output or PROJECT / "data" / f"{label}-d9-weighted-cells.tsv"
    output.write_text(trace)
    print(f"171-column spatial word = {total}")
