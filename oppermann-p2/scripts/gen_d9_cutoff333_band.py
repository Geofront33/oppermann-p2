#!/usr/bin/env python3
"""Generate run receipts for a marked ledger at cutoff 333."""

import argparse
import gzip
import json
from pathlib import Path
from struct import iter_unpack

from gen_d9_coarse_band import rectangle_quote
from gen_d9_power_registry import lean_source, packed_source
from gen_terminal_1837_spatial import exponents, fraction, product
from gen_terminal_bands import ANALYTIC, PROJECT, Q, Band, emit_numbers
from gen_terminal_bands import replace_proof_block, substitute_integers
from scout_d9_geometric_runs import grouped_rows


def write_source(path, contents):
    if not path.is_file() or path.read_text() != contents:
        path.write_text(contents)


def build_receipts(band, source, profiles, split_starts):
    registry = {}
    records = []
    total = 0
    normalizer = fraction(248 * band.z, 400)

    def add_power(exponent, denominator, word):
        key = exponent * (32 // denominator)
        registry[key] = min(word, registry.get(key, word))

    with gzip.open(source, "rt") as raw:
        methods = [tuple(map(int, line.split())) for line in raw]
    levels = {i: j for i, j, *_ in methods}
    remaining_splits = set(split_starts)
    for i, grouped in grouped_rows(band.start, band.z, band.y, profiles, methods):
        level = levels[i]
        score = 4 * band.start
        receipts = []
        for receipt in grouped:
            first, count, mode, shift, *_ = receipt
            key = (i, first)
            if key not in remaining_splits:
                receipts.append(receipt)
                continue
            if count < 2 or mode == 5:
                raise ValueError(f"invalid subdivision at marked bit {i}, row {first}")
            remaining_splits.remove(key)
            density = fraction(623, 1000) if first >= 15 else Q
            for r in range(first, first + count):
                _, word, roots = rectangle_quote(mode, shift, i, r, score, density)
                receipts.append((r, 1, mode, shift, word, word, *roots))
        for receipt in receipts:
            records.append(" ".join(map(str, (i, *receipt))))
            first, count, mode, shift, expected, *_ = receipt
            if mode == 5:
                continue
            last = first + count - 1
            density = fraction(623, 1000) if last >= 15 else Q
            slack = (level + 3) // 4 - last
            if slack <= 15:
                if count != 1:
                    raise ValueError("a terminal density must address one modulus bit")
                density = min(density, profiles[slack][level])
            powers, word, _ = rectangle_quote(mode, shift, i, last, score, density)
            if word != expected:
                raise ValueError("the grouped receipt does not match its last rectangle")
            if mode == 0:
                exponent = 8 * (i + last) - score
                add_power(exponent, 8, powers[1])
                add_power(exponent, 4, powers[2])
            else:
                p, t = (i, last) if mode in (2, 4) else (last, i)
                box = shift if mode in (3, 4) else p
                u, v, w = exponents(score, p, t, box)
                add_power(u, 8, powers[2])
                add_power(v, 32, powers[3])
                add_power(w, 32, powers[4])
                add_power(box - p, 1, powers[5])
                if mode == 4:
                    add_power(-box, 8, powers[6])
        weight = fraction(band.y - max(band.z, 4 * i), band.y)
        total += product(weight, product(normalizer, sum(run[5] for run in receipts)))
    if remaining_splits:
        raise ValueError(f"archived subdivisions did not identify grouped rows: {sorted(remaining_splits)}")
    return records, registry, total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profiles", type=Path, help="directory with the checked cutoff-333 channel words")
    parser.add_argument("--height", type=int, default=824)
    args = parser.parse_args()
    h = args.height
    archive = PROJECT / "data/d9-wide" / str(h)
    params = json.loads((archive / "endpoints.json").read_text())
    cutoff = params["cutoff"]
    band = Band(h, params["endpoints"][-1]["stop"], cutoff, params["trim"],
                params["refund_step"], cutoff // 8 * 8 + 8 * params["refund_rows"])
    if cutoff != 333 or params["anchor"] != h:
        raise ValueError("the archived band must start at the requested height and use cutoff 333")
    profiles = {
        i + 2: list(map(int, (args.profiles / f"CompactWidth1932Cutoff333Channel{i}.txt")
                        .read_text().splitlines()))
        for i in range(1, 14)
    }
    levels = [j for (j,) in iter_unpack("<H", (archive / "levels.bin").read_bytes())]
    subdivisions = archive / "subdivisions.json"
    split_starts = set()
    if subdivisions.is_file():
        split_starts = {tuple(key) for key in json.loads(subdivisions.read_text())}
    records, registry, total = build_receipts(band, archive / "methods.tsv.gz", profiles, split_starts)
    if len(levels) != band.split - band.first_bit or total > params["spatial_cap"]:
        raise ValueError(f"unexpected levels or spatial charge {total}")
    write_source(PROJECT / f"data/d9-coarse-{h}.runs.tsv", "\n".join(records) + "\n")
    write_source(ANALYTIC / f"BrunPowerRegistry{h}.lean", lean_source(h, registry))
    write_source(ANALYTIC / f"D9PackedPowerBank{h}.lean", packed_source(str(h), registry))
    write_source(ANALYTIC / f"D9CoarseLevels{h}.lean", f"""import OppermannP2.Analytic.D9TerminalSpatial

namespace OppermannP2.D9Terminal.H{h}

def anchor : Anchor := ⟨{h},{band.z},{band.y}⟩
private def levelsData : Array ℕ := #[{', '.join(map(str, levels))}]
def level (i : ℕ) : ℕ := levelsData[i-{band.first_bit}]?.getD 0

end OppermannP2.D9Terminal.H{h}
""")
    support = (ANALYTIC / "D9CoarseProfiles836.lean").read_text()
    write_source(ANALYTIC / f"D9CoarseProfiles{h}.lean",
        substitute_integers(support, {836: h, 339: band.z, 84: band.first_bit}))

    nums = emit_numbers(band, params["harmonic_groups"], {
        1860: h, 1883: band.end, 751: band.z, 3672: band.y,
        187: band.first_bit, 897: band.split,
        8415559599086: params["harmonic"], 130440308840: params["refund"],
    }, str(total))
    nums = nums.replace(f"TerminalSpatialReplay.D9TerminalSpatialInput{h}",
                        f"OppermannP2.Analytic.D9CoarseLevels{h}")
    nums = replace_proof_block(nums, "theorem positive_height", "#print axioms harmonic_exact", "")
    nums = nums.replace("#print axioms positive_height\n", "")
    write_source(ANALYTIC / f"D9TerminalNumbers{h}.lean", nums)
    print(f"{len(records)} grouped receipts, {len(registry)} powers, spatial={total}")


if __name__ == "__main__":
    main()
