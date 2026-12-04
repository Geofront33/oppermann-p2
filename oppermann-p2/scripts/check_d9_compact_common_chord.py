#!/usr/bin/env python3
"""Replay the D8 chord shared by the two Z233 marking bands at 2260–2293."""

import argparse
import csv
from fractions import Fraction
import json
from math import ceil
from pathlib import Path
import runpy
import sys

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT))

from check_d9_compact_band import parity_physical
from check_d9_compact_cell import analytic_refund_terms
from scripts.check_d9_signed_chord import ROUTE_MIRROR


def load(path):
    return json.loads(path.read_text())


def receipt_rows(archive, boxes):
    profiles = {}
    physical = {}
    marker_allowance = 0
    for band in ("2260-2276", "2276-2293"):
        source = archive / band
        rows = load(source / "summary.json")["rows"][:-1]
        signed = load(source / "signed-chord.json")
        marker_allowance = max(marker_allowance, signed["marker_allowance"])
        endpoints = {int(a): rec for a, rec in signed["endpoint_costs"].items()}
        credits = [{} for _ in rows]
        with (source / "pair-readouts.tsv").open() as stream:
            for rec in csv.DictReader(stream, delimiter="\t"):
                if rec["analytic"] == "0":
                    credits[int(rec["k"])][int(rec["p"]), int(rec["q"])] = int(rec["bill"])
        with (source / "pairs.tsv").open() as stream:
            for rec in csv.DictReader(stream, delimiter="\t"):
                key = int(rec["p"]), int(rec["q"])
                if key in boxes:
                    continue
                support = tuple(int(rec[f"profile_{i}"].split(",")[1]) for i in range(1, 16))
                shape = (int(rec["level"]), int(rec["penalty"]), int(rec["error"]), support)
                if profiles.setdefault(key, shape) != shape:
                    raise ValueError(f"Different analytic shape for box {key}")
        interior = {r["a"]: r["fixed_refund_lower"] for r in
                    parity_physical(source, True, frozen_refund=True, gross_growth=True)}
        for row, credit, out in zip(rows, credits, signed["rows"], strict=True):
            a, y = row["a"], row["Y"]
            if set(credit) != boxes:
                raise ValueError(f"Different physical refund set at score {a}")
            prior = y * sum(credit.values()) if a in endpoints else interior[a] + 1
            physical[a] = dict(Y=y, J=row["J"], base=out["physical_lower"] - prior, boxes=credit,
                               markers={k: rec["mark"] for k, rec in endpoints.items() if k % 2 == a % 2})
    return profiles, physical, marker_allowance


def chord(a, left, right, start, end):
    return Fraction((right - a) * start + (a - left) * end, right - left)


def check(archive, weights=(1, 1, 1, 1), budget=90_000_000, list_parts=False):
    route_price = runpy.run_path(str(ROUTE_MIRROR))["route_price"]
    first, last = (2260, 2261), (2292, 2291)
    common, odd = load(archive / "common-physical-boxes.json")
    if common != odd:
        raise ValueError("The physical refund sets differ by parity")
    boxes = set(map(tuple, common))
    profiles, physical, marker_allowance = receipt_rows(archive, boxes)
    prices = {a: [] for a in (*first, *last)}
    gaps, exponents, route_codes = [], [], []
    for (p, q), (level, _, error, support) in profiles.items():
        code, _, _ = route_price(2260, p, q, level, support, 233)
        route_codes.append((p, q, code))
        for a in prices:
            row = physical[a]
            _, spatial, exponent = route_price(a, p, q, level, support, 233, code)
            terms = list(analytic_refund_terms(p, q, error, row["J"], row["Y"], 233))
            gaps.append(terms[0][1])
            exponents.append(exponent)
            prices[a].extend((mass - spatial) * weight // (denominator * row["Y"])
                             for mass, weight, denominator in terms)
    spatial_allowance = 105 * ceil(Fraction(62 * 233, 100)) + 1
    pair_allowance = ceil(len(profiles) * (spatial_allowance * Fraction(4 * max(gaps) + 30, 4 * 1104) + 31))
    if min(gaps) < 16 or marker_allowance + pair_allowance > budget:
        raise ValueError("The shared route fails the gap or rounding test")
    prices_at_endpoints, physical_slopes = {}, []
    endpoint_parts = {}
    route_words = [code for _, _, code in route_codes]
    for parity, (lo, hi) in enumerate(zip(first, last)):
        left_weight, right_weight = weights[2 * parity:2 * parity + 2]
        mask = [i for i, (x, y) in enumerate(zip(prices[lo], prices[hi], strict=True))
                if left_weight * x + right_weight * y > 0]
        for i in mask:
            route_words[i // 31] |= 1 << (46 + 31 * parity + i % 31)
        prices_at_endpoints[lo] = physical[lo]["Y"] * sum(prices[lo][i] for i in mask)
        prices_at_endpoints[hi] = physical[hi]["Y"] * sum(prices[hi][i] for i in mask)
        if list_parts:
            for a in (lo, hi):
                words = {(p, q): 0 for p, q, _ in route_codes}
                for i in mask:
                    p, q, _ = route_codes[i // 31]
                    words[p, q] += prices[a][i]
                endpoint_parts[a] = [(p, q, word) for (p, q), word in sorted(words.items())]
        y0, j0 = physical[lo]["Y"], physical[lo]["J"]
        values = physical[lo]["boxes"]
        slope = sum(Fraction(y0 * bill, 4 * (j0 - y0) - 16 * (p + q) - 2) for (p, q), bill in values.items())
        physical_slopes.append((y0, y0 * sum(values.values()), slope))
    results = []
    for a, row in physical.items():
        y = row["Y"]
        lo, hi = first[a % 2], last[a % 2]
        y0, principal, slope = physical_slopes[a % 2]
        physical_refund = principal + 4 * (y - y0) * slope - (0 if a == lo else 256 * len(boxes) * y)
        analytic_refund = chord(a, lo, hi, prices_at_endpoints[lo], prices_at_endpoints[hi])
        lc, rc = sorted(row["markers"])
        marked = chord(a, lc, rc, physical[lc]["Y"] * row["markers"][lc], physical[rc]["Y"] * row["markers"][rc])
        margin = (row["base"] + physical_refund + analytic_refund - marked) // y - budget
        results.append(dict(a=a, margin=margin, physical_refund=physical_refund // y, analytic_refund=analytic_refund // y))
    worst = min(results, key=lambda row: row["margin"])
    report = dict(weights=list(weights), budget=budget, marker_allowance=marker_allowance, pair_allowance=pair_allowance,
                min_margin=worst["margin"], worst_score=worst["a"], pair_shapes=len(profiles), pair_min_gap=min(gaps),
                pair_max_gap=max(gaps), pair_max_exponent=max(exponents), frozen_physical_count=len(boxes),
                analytic_endpoints=prices_at_endpoints, rows=results,
                routes=[(p, q, str(word)) for (p, q, _), word in zip(route_codes, route_words, strict=True)])
    if list_parts:
        report["analytic_endpoint_parts"] = endpoint_parts
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--list-parts", action="store_true")
    args = parser.parse_args()
    print(json.dumps(check(args.archive, list_parts=args.list_parts), indent=2))
