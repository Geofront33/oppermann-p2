#!/usr/bin/env python3
"""Recompute the directed weighted D6 and D7 words at one quarter score."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
import gzip
import json
import mmap
from pathlib import Path
from struct import iter_unpack, unpack_from

from gen_d9_coarse_band import rectangle_quote, sqrt_ceiling
from gen_terminal_1837_spatial import fraction, product, root_word
from gen_terminal_bands import Q, WIDTH, ceil, prime_mass_prefix, weighted


POSITIVE_SUPPORT = (0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 6, 6, 7, 7, 7,
                    8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 10, 13, 13, 14, 14, 15, 15, 16, 16)
NEGATIVE_SUPPORT = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 6,
                    6, 6, 6, 7, 7, 8, 8, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10)
DENOMINATOR_MILLI = (1000, 2000, 2500, 3416, 4141, 4765, 5450, 6172, 6878, 7577, 8265)


@cache
def sharp_lags(mode, shift):
    """Copy the rational factors used by the two checked weighted D7 variants."""
    if mode == 3:
        upper_pos = Fraction(4, 15)
        upper_neg = Fraction(4, 3)
        return (min(upper_pos, Fraction(622, 1000)*upper_pos+Fraction(32*385, 1000*2**shift)),
                min(upper_neg, Fraction(622, 1000)*upper_neg+Fraction(32, 2**(shift//2))))

    def alpha(d):
        bound = Fraction(100, 69*d)
        return min(bound, Fraction(1000, DENOMINATOR_MILLI[d])) if d < 11 else bound

    if shift < 42:
        dp, dm = POSITIVE_SUPPORT[shift], NEGATIVE_SUPPORT[shift]
    else:
        dp = dm = shift//2-shift.bit_length()
    pos = Fraction(2, 15) if dp == 0 else Fraction(4, 15)*alpha(dp)+Fraction(385, 1000*2**(shift-2*dp))
    neg = Fraction(2, 3) if dm == 0 else Fraction(4, 3)*alpha(dm)+Fraction(2, 2**(shift//2-dm))
    return pos, neg


def rectangle(mode, shift, i, r, score, density, lag_factors="ordinary", separate_norms=False):
    """Use the rounding of WeightedD6Budget.word and WeightedBrunBudget.word."""
    if i < 47:
        return rectangle_quote(mode, shift, i, r, score, density)[1]
    modulus = min(density, fraction(365, 1000)) if r >= 15 else density
    if mode == 0:
        return rectangle_quote(mode, shift, i, r, score, density)[1]
    if mode in (3, 4):
        words, price, roots = rectangle_quote(mode, shift, i, r, score, modulus)
        use_sharp = lag_factors in (("squarefree", "both") if mode == 3 else ("selberg", "both"))
        if use_sharp:
            _, _, diagonal, positive, negative, _, _ = words
            outer, _, _, length, _ = roots
            if separate_norms:
                prime = fraction(989989, 690000*i)
                outer = root_word(product(prime, modulus))
            alpha, beta = sharp_lags(mode, shift)
            scaled_diagonal = ceil(255*diagonal, 100)
            scaled_pos = ceil(972*product(root_word(fraction(alpha.numerator, alpha.denominator)), positive), 100)
            scaled_neg = ceil(2620*product(root_word(fraction(beta.numerator, beta.denominator)), negative), 100)
            norm = sqrt_ceiling(scaled_diagonal**2+scaled_pos**2+scaled_neg**2)
            price = product(outer, product(length, norm))
        word = ceil(77*price, 100)
        return ceil(973*word, 1000) if separate_norms else word
    (_, _, diagonal, positive, negative, _, _), _, _ = rectangle_quote(mode, shift, i, r, score, density)
    prime = fraction(1001, 690*i)
    outer = root_word(product(prime, modulus))
    factor = root_word(density if mode == 1 else prime)
    price = ceil(255*diagonal, 100)+product(factor, ceil(66*positive, 10))
    price += product(root_word(factor), ceil(2782*negative, 100))
    return ceil(80*product(outer, price), 100)


def marked_words(cutoff, trim, anchor, score, levels, methods, profiles, a8, lag_factors, separate_norms=False):
    norm = fraction(248*cutoff, 400)
    charges = []
    for i, level in levels.items():
        quarter = (level+3)//4
        row = methods[i]
        if [(j, r) for j, r, _, _ in row] != [(level, r) for r in range(quarter-2)]:
            raise ValueError(f"incomplete modulus rectangle set at marked bit {i}")
        if any(mode not in range(5) for _, _, mode, _ in row):
            raise ValueError(f"invalid rectangle method at marked bit {i}")
        early = min(quarter-2, max(0, (anchor-1)//2+1-(i+22)))
        word = early
        for _, r, mode, shift in row[early:]:
            density = fraction(623, 1000) if r >= 15 else Q
            if quarter-r <= 15:
                density = min(density, profiles[quarter-r][level])
            word += rectangle(mode, shift, i, r, score, density, lag_factors, separate_norms)
        lo = max(cutoff, 4*i)
        hi = min(trim, 4*(i+1))
        harmonic = product(weighted(4*lo, 4*hi, trim), Q+ceil(a8[level], 32))
        spatial = product(fraction(trim-lo, trim), product(norm, word))
        charges.append((i, harmonic, spatial))
    return charges


def cofactor_words(lanes, cutoff, trim, score, split):
    offset = 2*(14432-score)+16
    rounded = 4*ceil(offset, 4)
    if not 2*trim <= score+1 < 3*trim or score+1 > cutoff+2*trim or rounded+4*trim >= WIDTH:
        raise ValueError("score and trim are incompatible")
    checkpoint = rounded+2*(cutoff-212)*WIDTH
    rough = Q-lanes[checkpoint+WIDTH]
    late = sum(product(weighted(4*v, 4*(v+1), trim), Q+lanes[checkpoint+4*(v+1)])
               for v in range(4*split, trim))

    norm = 27**4
    mass = prime_mass_prefix(212)
    cap = min((WIDTH-1-rounded)//4, score-trim)
    refund_rows = []
    for v in range(cutoff+1, 385):
        start = rounded+(2*(v-212)+1)*WIDTH
        left = mass[v]-mass[v-1]
        den = Q**2*v*(norm+11)*trim
        total = count = 0
        for w in range(v, cap-v+1):
            err = lanes[start+4*(v+w)]
            if err >= Q:
                continue
            right = max(0, left-1) if w == v else mass[w]-mass[w-1]
            credit = (left*right*(Q-err)*cutoff*norm*(score+1-trim-v-w)
                      // (den*(2 if v == w else 1)))
            if credit:
                count = w-v+1
                total += credit
        refund_rows.append((v, count, total))
    return rough, late, refund_rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--profiles", type=Path, required=True)
    parser.add_argument("--profile-prefix", help="prefix before the cutoff number in the channel filenames")
    parser.add_argument("--profile-addon", type=int, default=0)
    parser.add_argument("--a8", type=Path, required=True)
    parser.add_argument("--lanes", type=Path, required=True)
    parser.add_argument("--score", type=int)
    parser.add_argument("--trim", type=int, help="change the trim within the same marked-bit range")
    parser.add_argument("--anchor-spatial", action="store_true",
                        help="use one anchor price and directed quarter-slow decay")
    parser.add_argument("--lag-factors", choices=("ordinary", "squarefree", "selberg", "both"), default="ordinary")
    parser.add_argument("--separate-norms", action="store_true",
                        help="use the sharper low and high prime-axis squared norms in both D7 modes")
    args = parser.parse_args()
    if args.separate_norms and args.lag_factors != "both":
        parser.error("separate squared norms require both sharp lag factors")
    data = json.loads((args.candidate / "opening.json").read_text())
    anchor, cutoff, trim = (data[k] for k in ("height", "Z", "Y"))
    if args.trim is not None:
        if ceil(args.trim, 4) != ceil(trim, 4):
            raise ValueError("changing the marked-bit range requires a new ledger")
        trim = args.trim
    score = data["score"] if args.score is None else args.score
    opening_score = data["score"]
    if score < opening_score:
        raise ValueError("the marked ledger cannot be moved to an earlier score")
    if args.profile_addon < 0:
        raise ValueError("the profile addon must be nonnegative")
    levels = dict(enumerate((j for (j,) in iter_unpack("<H", (args.candidate / "levels.bin").read_bytes())),
                            cutoff//4))
    methods = defaultdict(list)
    with gzip.open(args.candidate / "methods.tsv.gz", "rt") as stream:
        for line in stream:
            i, j, r, mode, shift, *_ = map(int, line.split())
            methods[i].append((j, r, mode, shift))
    profiles = {}
    prefixes = (args.profile_prefix,) if args.profile_prefix else ("Width1932Cutoff", "Width1932Score")
    for i in range(1, 14):
        paths = [args.profiles / f"{prefix}{cutoff}Channel{i}.txt" for prefix in prefixes]
        path = next((p for p in paths if p.is_file()), paths[0])
        profiles[i+2] = [int(word)+args.profile_addon for word in path.read_text().splitlines()]
    a8 = unpack_from("<28252Q", args.a8.read_bytes(), 28252*8)
    spatial_score = opening_score if args.anchor_spatial else score
    charges = marked_words(cutoff, trim, anchor, spatial_score, levels, methods, profiles, a8,
                           args.lag_factors, args.separate_norms)
    with args.lanes.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as mapped:
        with memoryview(mapped).cast("Q") as lanes:
            rough, late, refund_rows = cofactor_words(lanes, cutoff, trim, score, max(levels)+1)
    harmonic = sum(h for _, h, _ in charges)
    spatial = sum(s for _, _, s in charges)
    decay = 1000
    if args.anchor_spatial:
        delta = score-opening_score
        decay = next(w for w in range(1001) if w**32 * 2**(3*delta) >= 1000**32)
        spatial = ceil(spatial*decay, 1000)
    refund = sum(amount for _, _, amount in refund_rows)
    initial = Fraction(rough*(3*trim-score-1), trim)
    rounding = 2*len(levels)+7
    net = initial-harmonic-spatial-late+refund-rounding
    print(json.dumps(dict(score=score, cutoff=cutoff, trim=trim, rough=rough,
                          initial=initial.numerator//initial.denominator, harmonic=harmonic,
                          spatial=spatial, spatial_score=spatial_score, spatial_decay_milli=decay,
                          lag_factors=args.lag_factors,
                          **({"separate_norms": True} if args.separate_norms else {}),
                          late=late, refund=refund, rounding=rounding,
                          margin=net.numerator//net.denominator,
                          margin_numerator=net.numerator, margin_denominator=net.denominator,
                          charges=charges, refund_rows=refund_rows), indent=2))


if __name__ == "__main__":
    main()
