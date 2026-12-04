#!/usr/bin/env python3
"""Recompute the exact two-power D9 numerics for an archived fixed spatial ledger."""

import argparse
from collections import defaultdict
from fractions import Fraction
import gzip
import json
import mmap
from pathlib import Path
from struct import iter_unpack, unpack_from

from gen_d9_coarse_band import rectangle_quote, upper_div
from gen_terminal_1837_spatial import fraction, product
from gen_terminal_bands import Band, Q, WIDTH, ceil, prime_mass_prefix, weighted
from scout_d9_geometric_runs import grouped_rows


def fast_run_word(mode, powers, roots):
    diagonal = upper_div(255 * powers[2], 100)
    negative_power = powers[4]
    if mode in (1, 2):
        outer, _, quarter_root, _, _ = roots
        negative = product(quarter_root, upper_div(2782 * negative_power, 100))
        return outer * (diagonal + negative) // (2 * Q)
    outer, _, beta_root, length, norm = roots
    negative = upper_div(2620 * product(beta_root, negative_power), 100)
    if norm == 0:
        return 0
    return outer * length * (diagonal**2 + negative**2) // (2 * Q**2 * norm)


def spatial_words(band, profiles, methods, levels):
    normalizer = fraction(248 * band.z, 400)
    fast_by_mode = defaultdict(int)
    fast_by_bit = {}
    spatial = 0
    for i, runs in grouped_rows(band.start, band.z, band.y, profiles, methods):
        weight = fraction(band.y - max(band.z, 4 * i), band.y)
        spatial += product(weight, product(normalizer, sum(run[5] for run in runs)))
        level = levels[i]
        quarter = (level + 3) // 4
        fast_for_bit = defaultdict(int)
        for first, count, mode, shift, endpoint, *_ in runs:
            if mode in (0, 5):
                continue
            last = first + count - 1
            density = fraction(623, 1000) if last >= 15 else Q
            if quarter - last <= 15:
                density = min(density, profiles[quarter - last][level])
            powers, word, roots = rectangle_quote(mode, shift, i, last, 4 * band.start, density)
            if word != endpoint:
                raise ValueError(f"changed endpoint word at bit {i}, modulus row {last}")
            fast_for_bit[mode] += fast_run_word(mode, powers, roots)
        for mode, fast in fast_for_bit.items():
            fast_by_mode[mode] += fast * weight * normalizer // Q**2
        fast_by_bit[i] = sum(fast_for_bit.values()) * weight * normalizer // Q**2
    return spatial, dict(fast_by_mode), fast_by_bit


def read_panels(band, config, data, cofactor_first, harmonic, slow, fast):
    ratio, fast_ratio = Fraction(193, 250), Fraction(13, 20)
    prefix = prime_mass_prefix(cofactor_first)
    unit_rounding = config["rounding"] + 2
    refunds = {}
    results = []
    for panel in config["panels"]:
        start, stop, ref = (panel[k] for k in ("start", "stop", "refund_height"))
        if ref not in refunds:
            read = Band(ref, ref + 1, band.z, band.y, band.step, band.bank_high)
            refunds[ref] = sum(read.refunds(data, prefix, cofactor_first))
        refund = refunds[ref]
        offset = Band.address(start) + 2 * (band.z - cofactor_first) * WIDTH
        rough = Q - data[offset + WIDTH]
        late = sum(
            ceil(weighted(4 * (word - 1), 4 * word, band.y) * (Q + data[offset + 4 * word]), Q)
            for word in range(4 * band.split + 1, band.y + 1)
        )
        endpoints = []
        for h in (start, stop - 1):
            d = h - band.start
            margin = (
                Fraction(rough * (3 * band.y - 4 * (h + 1)), band.y)
                - harmonic - late - 1 + refund - unit_rounding
                - slow * ratio**d - fast * fast_ratio**d
            )
            endpoints.append(dict(height=h, numerator=margin.numerator, denominator=margin.denominator,
                                  floor=margin.numerator // margin.denominator))
        results.append(dict(**panel, rough=rough, late=late, refund=refund, endpoints=endpoints))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--profiles", type=Path, required=True)
    parser.add_argument("--d3", type=Path, required=True)
    parser.add_argument("--a8", type=Path, required=True)
    parser.add_argument("--first-cofactor-cutoff", type=int, default=212)
    args = parser.parse_args()
    config = json.loads((args.archive / "input.json").read_text())
    band = Band(config["anchor"], config["panels"][-1]["stop"], config["cutoff"], config["trim"],
                config["right_width"], config["bank_last"])
    levels = dict(enumerate(
        (j for (j,) in iter_unpack("<H", (args.archive / "levels.bin").read_bytes())),
        band.first_bit,
    ))
    with gzip.open(args.archive / "methods.tsv.gz", "rt") as stream:
        methods = [tuple(map(int, line.split())) for line in stream]
    if list(levels) != list(range(band.first_bit, band.split)) or any(
        levels.get(i) != level for i, level, *_ in methods
    ):
        raise ValueError("the rectangle methods and marked levels differ")
    profiles = {
        i + 2: list(map(int, (args.profiles / f"CompactWidth1932Cutoff{band.z}Channel{i}.txt")
                        .read_text().splitlines()))
        for i in range(1, 14)
    }
    a8_width = 28252
    a8_upper = unpack_from(f"<{a8_width}Q", args.a8.read_bytes(), a8_width * 8)
    harmonic = sum(
        ceil(weighted(max(4 * band.z, 16 * i), min(4 * band.y, 16 * (i + 1)), band.y)
             * (Q + ceil(a8_upper[level], 32)), Q)
        for i, level in levels.items()
    )
    spatial, fast_by_mode, _ = spatial_words(band, profiles, methods, levels)
    cap = config["spatial_cap"]
    fast = sum(fast_by_mode.values())
    if not 0 <= fast <= spatial <= cap:
        raise ValueError("the anchored spatial word and fast share are out of bounds")
    slow = cap - fast
    with args.d3.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as mapped:
        with memoryview(mapped).cast("Q") as data:
            panels = read_panels(band, config, data, args.first_cofactor_cutoff, harmonic, slow, fast)
    reserve = min(
        ceil(endpoint["numerator"], endpoint["denominator"]) - 1
        for panel in panels for endpoint in panel["endpoints"]
    )
    print(json.dumps(dict(harmonic=harmonic, spatial=spatial, slow=slow, fast=fast,
                          fast_by_mode=fast_by_mode, reserve=reserve, panels=panels), indent=2))


if __name__ == "__main__":
    main()
