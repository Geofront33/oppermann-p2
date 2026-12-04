# Selberg short-interval bound for D7

The short-interval proof adapts the Selberg upper weights and denominator from PrimeNumberTheoremAnd revision `471f10c8164d59ed782680c5cd5d884e632e43c9`. The accompanying Apache 2.0 license applies to those files.

With `D ≥ 1`, the primes greater than `D²` among `b − a` consecutive integers are at most `(b − a)/log(D + 1) + D²`. The remainder uses the discrepancy at most one for every divisor and the number of pairs of nonzero Selberg weights, each supported on `d ≤ D`.

For lag length `R = 2^b`, use a dyadic support `D = 2^d`. Any choice of `α` proved by `PrimeIntervalDensity D α` yields the positive factor `(4/15)α + 0.385 D²/R` and the negative factor `(4/3)α + 2D/√R`. The negative split is at `D²`. The fallback for even prime gaps is `2/15` and `2/3`, respectively. The logarithmic density `100/(69d)` works for all `d ≥ 1`. The smaller supports also use the exact finite Selberg denominator.

## Replay

The comparison program checks the fixed-point arithmetic of the archive's dyadic rectangle factors for every `1 ≤ b ≤ 4096` using the archive's directed rounding. From the Oppermann project directory, extract the Legendre numerical archive and compile against its dyadic sources.

~~~sh
scratch=$(mktemp -d)
tar -xf ../legendre-p2-journal/numerical-verification.tar.gz -C "$scratch"
c++ -O2 -std=c++20 -I "$scratch/numerical-verification/dyadic" \
  OppermannP2/Analytic/BrunSelberg/check_factor_domination.cpp -o "$scratch/compare_factors"
"$scratch/compare_factors"
~~~

The initial exploratory replay used the logarithmic density and even-gap fallback, with the short lag split optimized over dyadic choices independently of `D`. It printed the following D9 numerators with the existing fixed-point normalization and level selections. Each cell represents a unit interval of the quarter-score `4 log₂ X`.

| Quarter-score cells | Least D9 numerator | Cell |
| --- | ---: | ---: |
| `[1956,1972)` | 5,023,719,377 | 1956 |
| `[1972,1982)` | 1,886,583,168 | 1972 |
| `[1982,2210)` | 1,369,765,381 | 1982 |

The numerical replay certifies the comparison of the replacement factors with the inputs to the existing D9 checks. The D9 rectangles, sieve tables and positive margins require their own replay.
