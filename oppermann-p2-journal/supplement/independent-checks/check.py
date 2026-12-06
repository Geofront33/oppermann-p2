#!/usr/bin/env python3
"""Check the paper's portable finite ledgers with Python's standard library."""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path


DATA = Path(__file__).resolve().parent
Q = 1 << 43


def table(name):
    with (DATA / name).open(encoding="utf-8", newline="") as source:
        return list(csv.DictReader(source, delimiter="\t"))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def check_shared_sieve(source_root=None):
    rows = table("spaced-six-rows.tsv")
    check(len(rows) == 632, "Expected 632 shared sieve rows")
    frontier = 4992
    reserves = []
    divisors = []
    for row in rows:
        lo, hi = int(row["lo"]), int(row["hi"])
        base, marked = int(row["base"]), int(row["marked"])
        check(lo == frontier and 0 < hi - lo <= 128, f"Invalid sieve row {lo}, {hi}")
        check(base >= 0 and marked >= 0, f"Negative input in row {lo}")
        y = hi - 400
        lam = hi - 1200
        saving = min(50, (lo - 1) // 128 - ceil_div(2 * hi, 384))
        check(saving >= 0, f"Negative endpoint saving in row {lo}")
        squares = ceil_div(Q * (1792 - 800 + 256), 5 * (1 << 14) * y)
        squares += ceil_div(2 * Q * lam, (1 << saving) * y)
        reserve = base * lam // y - marked - squares
        check(reserve >= 5008573, f"Insufficient reserve in row {lo}: {reserve}")
        divisor = ceil_div(2 * Q * lam, reserve * y)
        check(divisor <= 3421467, f"Count inequality fails in row {lo}: {divisor}")
        reserves.append((reserve, lo, hi))
        divisors.append((divisor, lo, hi))
        frontier = hi
    check(frontier == 31296, "Wrong final shared sieve score")
    if source_root is not None:
        from check_spaced_sources import check_seed, load_budgets, recompute
        source = source_root / "generated/spaced/SpacedSixBudgets.lean"
        archived = list(load_budgets(source))
        exported = [tuple(int(row[key]) for key in ("lo", "hi", "base", "marked")) for row in rows]
        check(archived == exported, "Portable row inputs differ from the frozen source budgets")
        check_seed([recompute(*row) for row in archived],
                   source_root / "generated/spaced-inputs/spacing6/initial/0.frame")
    print("632 shared sieve rows cover [4992, 31296].")
    print("Minimum reserve (value, lo, hi)", min(reserves))
    print("Maximum required count divisor (value, lo, hi)", max(divisors))


def check_d9_cover():
    frontier = previous_start = 1956
    seam = 4 * 1443
    entries_at_seam = []
    kinds = Counter()
    overlaps = 0
    factors = {"score": 1, "ofSquare": 1, "heightBand": 4, "rootBand": 4}
    for index, row in enumerate(table("d9-bands.tsv"), 1):
        kind = row["kind"]
        check(int(row["index"]) == index and kind in factors and row["declaration"],
              f"Invalid D9 row {index}")
        lo, hi = int(row["score_start"]), int(row["score_stop"])
        scale = factors[kind]
        check(lo == scale * int(row["source_start"]) and hi == scale * int(row["source_stop"]),
              f"Incorrect D9 score conversion in row {index}")
        check(previous_start <= lo <= frontier < hi, f"Invalid D9 cover at row {index}")
        overlaps += lo < frontier
        if lo <= seam < hi:
            entries_at_seam.append(index)
        kinds[kind] += 1
        previous_start, frontier = lo, hi
    check(kinds == {"score": 32, "ofSquare": 48, "heightBand": 93, "rootBand": 8},
          f"Wrong D9 cover census {kinds}")
    check(frontier == 5788 and entries_at_seam == [181], "Wrong D9 upper endpoint or seam")
    print(f"181 D9 bands cover [1956, 5788), with {overlaps} overlaps and no gaps.")


def sum_opening_readouts(name, key_names):
    totals = [0] * 4
    keys = [set() for _ in totals]
    for row in table(name):
        cell, bill = int(row["k"]), int(row["bill"])
        key = tuple(int(row[column]) for column in key_names)
        check(0 <= cell < 4 and key not in keys[cell] and bill >= 0,
              f"Invalid D9 receipt in {name}")
        totals[cell] += bill
        keys[cell].add(key)
    return totals, keys


def d9_square_debit(a, z):
    upper = Fraction(31 * z * Q, 50)
    upper *= Fraction(1, (1 << (z // 4)) - 1) + Fraction(2, 1 << (a // 24))
    return ceil_div(upper.numerator, upper.denominator)


def d9_margin(row):
    a, z = int(row["a"]), int(row["z"])
    y, rough = int(row["trim"]), int(row["rough"])
    check(y > 0 and 2 * y <= a + 1 < 3 * y and 0 <= rough, f"Invalid D9 parameters at {a}")
    gross = rough * (Q * (3 * y - a - 1) // y) // Q
    square = d9_square_debit(a, z)
    margin = gross - int(row["mark"]) - square + int(row["refund"])
    check(gross == int(row["gross"]) and square == int(row["square"])
          and margin == int(row["margin"]) and margin > 0,
          f"Incorrect or nonpositive D9 margin at {a}")
    return margin


def check_d9_samples():
    marks, mark_keys = sum_opening_readouts("opening-mark-readouts.tsv", ("i",))
    pairs, pair_keys = sum_opening_readouts("opening-pair-readouts.tsv", ("p", "q"))
    expected_marks = {(i,) for i in range(48, 240)}
    expected_cells = set(range(1956, 1960)) | set(range(1968, 1972))
    margins = {}
    for row in table("d9-sample-receipts.tsv"):
        a, z = int(row["a"]), int(row["z"])
        check(a in expected_cells and a not in margins and z == 192, f"Invalid D9 cell {a}")
        mark, refund = int(row["mark"]), int(row["refund"])
        if a < 1960:
            k = a - 1956
            check(mark_keys[k] == expected_marks, f"Wrong marked bits at {a}")
            check(len(pair_keys[k]) == 692 and pair_keys[k] == pair_keys[0],
                  f"Wrong pair boxes at {a}")
            check((mark, refund) == (marks[k], pairs[k]), f"Wrong receipt totals at {a}")
        margins[a] = d9_margin(row)
    check(margins.keys() == expected_cells, "Missing D9 examples")
    print("8 D9 sample margins", sorted(margins.items()))
    print("Opening receipts sum to the recorded 4 × 192 marked terms and 4 × 692 pair terms.")
    return {3}


def check_d9_compact():
    cover = table("d9-bands.tsv")
    scores = {}
    margins = []
    for row in table("d9-compact-margins.tsv"):
        band, a = int(row["band"]), int(row["a"])
        check(band in {1, 2, 4}, f"Wrong compact D9 band {band}")
        seen = scores.setdefault(band, set())
        check(a not in seen and int(row["z"]) == 192 and
              cover[band - 1]["declaration"].split(".")[0] == row["module"],
              f"Invalid compact D9 row at {a}")
        seen.add(a)
        margins.append((d9_margin(row), band, a))
    check(scores.keys() == {1, 2, 4}, "Missing compact D9 band")
    for band, seen in scores.items():
        lo, hi = (int(cover[band - 1][key]) for key in ("score_start", "score_stop"))
        check(seen == set(range(lo, hi)), f"Missing score in compact D9 band {band}")
    print(f"{len(margins)} positive scalar comparisons in 3 compact D9 bands.")
    return set(scores)


def check_d9_isolated():
    cover = table("d9-bands.tsv")
    checked = {}
    for row in table("d9-isolated-cells.tsv"):
        band, a = int(row["band"]), int(row["a"])
        check(band in {7, 8, 9} and band not in checked, f"Invalid isolated D9 row {band}")
        lo, hi = (int(cover[band - 1][key]) for key in ("score_start", "score_stop"))
        check(a == lo and hi == lo + 1, f"Incorrect isolated D9 interval at {band}")
        checked[band] = d9_margin(row)
    check(checked.keys() == {7, 8, 9}, "Missing isolated D9 band")
    print("3 isolated D9 bands with positive scalar comparisons.")
    return set(checked)


def check_d9_chords():
    cover = table("d9-bands.tsv")
    bands = {}
    endpoints = {}
    for row in table("d9-signed-chords.tsv"):
        band, lo, hi = (int(row[key]) for key in ("band", "lo", "hi"))
        floor, slack, verified = (int(row[key]) for key in ("lean_floor", "slack", "verified_floor"))
        check(1 <= band <= len(cover) and verified == floor - slack and verified > 0 and slack >= 0,
              f"Invalid chord metadata at band {band}")
        check((lo, hi) == tuple(int(cover[band - 1][key]) for key in ("score_start", "score_stop")),
              f"Incorrect chord band at {band}")
        check(row["archive"] != "-", "Unlinked signed chord row")
        a, y = int(row["a"]), int(row["trim"])
        physical, left, right = (int(row[key]) for key in ("physical", "chord_left", "chord_right"))
        scores = bands.setdefault(band, set())
        check(lo <= a < hi and a not in scores and y > 0, f"Invalid chord score cell {a}")
        scores.add(a)
        first = lo + (a - lo) % 2
        last = hi - 1 - (hi - 1 - a) % 2
        phase_data = (left, right, y - (a - lo) // 2, floor, slack)
        check(endpoints.setdefault((band, first), phase_data) == phase_data and first < last,
              f"Inconsistent chord for band {band}, parity {first % 2}")
        chord = Fraction((last - a) * left + (a - first) * right, last - first)
        margin = (physical - chord) / y - slack
        check(margin >= verified and margin.numerator // margin.denominator == int(row["archive_margin"]),
              f"Incorrect D9 chord margin at {a}")
    check(len(bands) == 22 and sum(map(len, bands.values())) == 279,
          "Wrong set of signed chord comparisons")
    for band, scores in bands.items():
        lo, hi = (int(cover[band - 1][key]) for key in ("score_start", "score_stop"))
        check(scores == set(range(lo, hi)), f"Missing signed chord cell in band {band}")
    print("22 signed D9 bands with all 279 score comparisons.")
    return set(bands)


def check_d9_panels():
    columns = ("B", "Y", "anchor", "harmonic", "late", "squares", "refund",
               "slow", "fast", "rounding")
    panels = {}
    by_band = {}
    floors = []
    for row in table("d9-quarter-panels.tsv"):
        band, panel, score = int(row["band"]), int(row["panel"]), int(row["score"])
        direction = row["direction"]
        inputs = tuple(int(row[key]) for key in columns)
        base, y, anchor, harmonic, late, square, refund, slow, fast, rounding = inputs
        d, reserve = int(row["displacement"]), int(row["reserve"])
        check(direction in {"left", "right"} and score == anchor + d and d >= 0
              and y > 0 and score + 1 <= 3 * y and 0 <= base <= Q
              and min(harmonic, late, square, refund, slow, fast, rounding) >= 0,
              f"Invalid quarter-score inputs at band {band}, score {score}")
        margin = Fraction(base * (3 * y - score - 1), y)
        margin += refund - harmonic - late - square - rounding - 2
        margin -= slow * Fraction(9371, 10000)**d + fast * Fraction(8974, 10000)**d
        floor = margin.numerator // margin.denominator
        check(margin > reserve > 0 and floor == int(row["margin_floor"]),
              f"Invalid quarter-score endpoint at band {band}, score {score}")
        endpoints = panels.setdefault((band, panel), {})
        check(direction not in endpoints, f"Duplicate quarter-score endpoint at {band}, {panel}")
        endpoints[direction] = (score, inputs, reserve)
        floors.append((floor, band, score))
    for (band, panel), endpoints in panels.items():
        check(endpoints.keys() == {"left", "right"}, f"Missing endpoint at {band}, {panel}")
        left, inputs, reserve = endpoints["left"]
        right, other_inputs, other_reserve = endpoints["right"]
        check(panel == left <= right and inputs == other_inputs and reserve == other_reserve,
              f"Endpoint data differ within band {band}, panel {panel}")
        by_band.setdefault(band, set()).update(range(left, right + 1))
    cover = table("d9-bands.tsv")
    check(by_band.keys() == set(range(54, 81)) and len(panels) == 105,
          "Wrong set of quarter-score panels")
    for band, scores in by_band.items():
        bounds = cover[band - 1]
        check(set(range(int(bounds["score_start"]), int(bounds["score_stop"]))) <= scores,
              f"Missing quarter-score panel at band {band}")
    print("27 D9 quarter-score bands, 105 panels and 210 positive endpoint comparisons.")
    print("Minimum endpoint floor (value, band, score)", min(floors))
    return set(by_band)


def prime_flags(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:min(limit + 1, 2)] = b"\x00" * min(limit + 1, 2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((limit - p * p) // p + 1)
    return flags


def verify_prime_window(a, b, gap, primes):
    # Only primes in (a, b + gap] can be needed to answer a query.
    previous = a
    for lo in range(a + 1, b + gap + 1, 1 << 22):
        hi = min(lo + (1 << 22), b + gap + 1)
        flags = bytearray(b"\x01") * (hi - lo)
        if lo < 2:
            flags[0] = 0
        for p in primes:
            if p * p >= hi:
                break
            start = max(p * p, ceil_div(lo, p) * p) - lo
            flags[start::p] = bytes((hi - 1 - lo - start) // p + 1)
        index = flags.find(1)
        while index != -1:
            anchor = lo + index
            check(anchor - previous <= gap, f"Prime gap above {previous} exceeds {gap}")
            if anchor >= b:
                return
            previous = anchor
            index = flags.find(1, index + 1)
    raise ValueError(f"Missing last prime anchor in window {a}, {b}, {gap}")


def check_initial(full):
    flags = prime_flags(513**2)
    for n in range(2, 513):
        middle = n * (n + 1)
        check(1 in flags[n * n + 1:middle] and 1 in flags[middle + 1:(n + 1)**2],
              f"Missing prime witness at n={n}")
    fixed = [(513, 11500, 2), (11501, 52000, 41),
             (52001, 115000, 199), (115001, 150000, 443)]
    frontier = 512
    for lo, hi, p in fixed:
        check(lo == frontier + 1 and flags[p] and 256 * p < lo
              and (hi + 1)**2 < (1 << 26) * p, f"Invalid fixed-prime band {lo}, {hi}")
        frontier = hi
    windows = {(0, 1 << 26, 256)}
    rows = table("prime-window-bands.tsv")
    for row in rows:
        lo, hi = int(row["lo"]), int(row["hi"])
        cap, base_gap = int(row["cap"]), int(row["base_gap"])
        a, b, local_gap = int(row["a"]), int(row["b"]), int(row["local_gap"])
        check(lo == frontier < hi and 0 < a < b, f"Invalid prime-window band {lo}, {hi}")
        check((hi + 1)**2 < cap * b and base_gap * a * b <= lo**2 * (b - a)
              and local_gap * (hi + 3) <= a, f"Prime-window inequality fails for {lo}, {hi}")
        windows.update(((0, cap, base_gap), (a, b, local_gap)))
        frontier = hi
    check(len(rows) == 29 and frontier == 1 << 39, "Incomplete prime-window cover")
    print("2–512 direct witnesses, 4 fixed-prime parameter rows and 29 window parameter rows.")
    if full:
        limit = isqrt(max(b + gap for _, b, gap in windows))
        primes = [i for i, flag in enumerate(prime_flags(limit)) if flag]
        for a, b, gap in sorted(windows):
            verify_prime_window(a, b, gap, primes)
            print(f"Prime window [{a}, {b}) with gap {gap} verified.", flush=True)
    else:
        print("Prime-window gap claims require --prime-windows.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime-windows", action="store_true",
                        help="sieve every initial prime window; this is substantially more work")
    parser.add_argument("--d9-report", type=Path, help="write the per-band D9 minimum margins as TSV")
    parser.add_argument("--spaced-source-root", type=Path,
                        help="compare the portable row inputs and seed readouts against the replay tree")
    args = parser.parse_args()
    check_initial(args.prime_windows)
    check_shared_sieve(args.spaced_source_root)
    check_d9_cover()
    samples = check_d9_samples()
    compact = check_d9_compact()
    isolated = check_d9_isolated()
    chords = check_d9_chords()
    panels = check_d9_panels()
    from check_d9_all import verify_all_margins
    verify_all_margins(table, args.d9_report, samples, compact, isolated, chords, panels)


if __name__ == "__main__":
    main()
