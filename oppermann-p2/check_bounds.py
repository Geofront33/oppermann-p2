"""Exact rational checks for the numerical comparisons in PROOF.md."""

from fractions import Fraction


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def exp_lower(x, degree):
    term = total = Fraction(1)
    for k in range(1, degree + 1):
        term *= x / k
        total += term
    return total


def log_lower(y, terms):
    t = (y - 1) / (y + 1)
    return 2 * sum(t ** (2 * k + 1) / (2 * k + 1) for k in range(terms))


def a6_upper(log_x, j_upper, prime_comparison):
    polynomial = (
        24 * 55 * prime_comparison**2 * j_upper**3
        + 2 * (44 + Fraction("2.4") * log_x) * j_upper
    )
    return (
        log_x / 4
        * (Fraction("2.63") * log_x)
        * polynomial
        / exp_lower(log_x / 58, 200)
    )


def a7_upper(log_x):
    polynomial = (
        (Fraction("0.27") * log_x) ** 5
        * (Fraction("0.38") * log_x)
        * (Fraction("0.70") * log_x)
        * 100
        * (1 + log_x)
    )
    return (
        7 * log_x / 4
        * polynomial
        / exp_lower(log_x / 58 - Fraction("65.2"), 300)
    )


def main():
    log2 = log_lower(Fraction(2), 12)
    log_ratio = log_lower(Fraction(5, 4), 8)
    log5 = 2 * log2 + log_ratio
    log10 = log2 + log5
    log_x = Fraction(2490)
    require(2 * (log5 + 540 * log10) > log_x, "Large-n cutoff")
    require(exp_lower(Fraction("0.6932"), 20) > 2, "Upper bound on log(2)")
    scaled_log = Fraction(62, 125) * log_x
    require(scaled_log > 1781 * Fraction("0.6932"), "First A10 row covers new cutoff")
    require(Fraction(62, 125) * 8900 <= 6369 * log2, "Last A10 row")
    require(
        2156 * log2 / Fraction("0.496") > 3000,
        "Start of the second A10 model group",
    )
    u = Fraction(31, 250)
    marked_error = Fraction(2, 5) + 24 / (u * log_x)
    require(marked_error * (2500 / log_x) ** 3 < 5, "Same A10 bin mass bounds")
    require(u * log_x > 22 * Fraction("0.6932"), "Density lemma cutoff")
    require(exp_lower(u * log_x, 4) > 20_000, "Prime comparison logarithm allowance")

    beta = Fraction(14, 29)
    g = Fraction(11, 20)
    alpha = 2 * (g - beta)
    require(
        min(beta - (g + alpha + u) / 2, beta - (7 * g / 4 - Fraction(1, 2)))
        > Fraction(1, 50),
        "A6 box-ratio exponents",
    )
    require(
        Fraction("0.38") * Fraction("0.70") * log_x**2
        < exp_lower(log_x / 50, 20),
        "A6 endpoint box ratios",
    )

    lower = 70_500_000_000_000
    upper = 39_000_000_000_000_000
    gap = 1724
    limit = 68_000_000_000_000_000_000
    require((lower + 1) ** 2 >= 2 * limit, "Lower gap-input endpoint")
    require((upper + 1) ** 2 < limit**2, "Upper gap-input endpoint")
    ratio = Fraction(gap * (upper + 3), limit) + Fraction(gap**2, lower)
    require(ratio < 1, "Product fits in a half-interval")

    require(exp_lower(Fraction("9.2104"), 100) > 10_000, "A6 J(2500)")
    require(exp_lower(Fraction(10), 100) > 12_000, "A6 J(3000)")
    repeated = Fraction(1, 1_000_000)
    repeated_cap = log_x / 4 * (
        1 / (exp_lower(u * log_x, 20) - 1)
        + Fraction(200, 99) / exp_lower(log_x / 6, 20)
    )
    require(repeated_cap < repeated, "Repeated-factor deduction")

    d_first = Fraction("0.00598")
    d_second = Fraction("0.00001")
    d_large = Fraction("0.00011055")
    prime_comparison = Fraction("0.062") * log_x + Fraction("1.5001")
    density_gain = 4 * u / Fraction("0.56")
    require(
        density_gain * a6_upper(log_x, Fraction("6.1052"), prime_comparison) < d_first,
        "A6 first",
    )
    require(a6_upper(Fraction(3000), Fraction("6.5"), Fraction(192)) < d_second, "A6 second")
    require(a7_upper(Fraction(8900)) < d_large, "A7")

    model_first = Fraction("0.00605")
    model_second = Fraction("0.00034")
    model_large = Fraction("0.00014584")
    require(Fraction(1_775_168_195_980, 2**48) > model_first, "A10 inherited first")
    require(Fraction(1_704_298_485_467, 2**48) > model_first, "A10 added rows")
    require(Fraction(97_404_680_845, 2**48) > model_second, "A10 second")
    cases = (
        (model_first, d_first, Fraction(851, 99000000)),
        (model_second, d_second, Fraction(32561, 99000000)),
        (model_large, d_large, Fraction(311, 9375000)),
    )
    for index, (model, discrepancy, expected) in enumerate(cases, start=1):
        margin = model - Fraction(100, 99) * discrepancy - repeated
        require(margin == expected and margin > 0, f"Positive tail margin {index}")
    print("Finite-range bounds and all three tail margins verified.")


if __name__ == "__main__":
    main()
