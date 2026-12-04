#!/usr/bin/env python3
"""Emit a quarter-height D9 ledger from archived marks and checked Z282 profiles."""

import argparse
import gzip
import json
from pathlib import Path
from struct import iter_unpack

from check_d9_dual_case import spatial_words
from gen_d9_cutoff333_band import build_receipts, write_source
from gen_d9_dual_run_table import check_table
from gen_d9_power_registry import lean_source, packed_source
from gen_terminal_bands import (ANALYTIC, PROJECT, Band, emit_numbers, replace_proof_block)


def emit_quarter_numbers(band, record):
    h, z, y, first, split = band.start, band.z, band.y, band.first_bit, band.split
    stop = record["stop_score"]
    low_lane = (2*(14432-(stop-1))+19)//4
    top_lane = low_lane+4*split+1
    source = emit_numbers(band, record["harmonic_groups"], {
        1860: h, 1883: stop, 751: z, 3672: y, 187: first, 897: split,
        8415559599086: record["harmonic"], 130440308840: 0,
    }, str(record["spatial_exact"]))
    source = source.replace(f"TerminalSpatialReplay.D9TerminalSpatialInput{h}",
                            f"OppermannP2.Analytic.D9CoarseLevels{h}")
    source = source.replace(f"OppermannP2.Analytic.D9TerminalSpatialInput{h}",
                            f"OppermannP2.Analytic.D9CoarseLevels{h}")
    source = source.replace("import OppermannP2.Analytic.D9TerminalWords",
                            "import OppermannP2.Analytic.D9QuarterReadouts")
    readout = f"""private def lowerLane : ℕ := packedLowerTail% physical, {low_lane}
private def topLane : ℕ := packedUpperTail% physical, {top_lane}

def rough (a : ℕ) : ℕ := QuarterReadouts.roughRead lowerLane {low_lane} a
def top (a : ℕ) : ℕ := QuarterReadouts.topRead topLane {top_lane} a {y} {split}

theorem rough_checked {{a : ℕ}} (last : a<{stop}) :
    scale-expandQuarter physical false (scoreOffset a)=rough a :=
  QuarterReadouts.rough_eq (by rfl) (by unfold scoreOffset; omega)

theorem top_checked {{a : ℕ}} (last : a<{stop}) :
    (∑ i∈Ico {split} {band.end_bit},markedBitWords (expandQuarter physical) (scoreOffset a) {z} {y} i) ≤ top a :=
  QuarterReadouts.top_le (start:={top_lane}) (by rfl) (by unfold scoreOffset; omega) (by decide)
"""
    source = replace_proof_block(source, "private def lowerLane", "open Lean Elab Term in", readout)
    source = replace_proof_block(source, "def spatialLimit", "#print axioms harmonic_exact", "")
    return source.replace("#print axioms positive_height\n", "")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("profiles", type=Path)
    args = parser.parse_args()
    h = args.height
    archive = PROJECT / "data/d9-dual-quarter282" / str(h)
    record = json.loads((archive / "endpoints.json").read_text())
    z = record["cutoff"]
    if record["anchor"] != h or z != 282:
        raise ValueError("unexpected anchor or cutoff")
    band = Band(h, h+1, z, record["trim"], 1, record["bank_last"])
    profiles = {
        i+2: list(map(int, (args.profiles / f"Width1932Score{z}Channel{i}.txt").read_text().splitlines()))
        for i in range(1, 14)
    }
    level_words = [j for (j,) in iter_unpack("<H", (archive / "levels.bin").read_bytes())]
    levels = dict(enumerate(level_words, band.first_bit))
    if len(levels) != band.split-band.first_bit:
        raise ValueError("the marked ledger is incomplete")
    source = archive / "methods.tsv.gz"
    with gzip.open(source, "rt") as stream:
        methods = [tuple(map(int, line.split())) for line in stream]
    if any(levels.get(i) != j for i, j, *_ in methods):
        raise ValueError("the marks and pricing data differ")
    exact, _, shares = spatial_words(band, profiles, methods, levels)
    records, registry, total = build_receipts(band, source, profiles, [])
    if not exact == total == record["spatial_exact"] <= record["spatial_cap"]:
        raise ValueError(f"the spatial charge has changed to {exact}/{total}")
    write_source(PROJECT / f"data/d9-coarse-{h}.runs.tsv", "\n".join(records)+"\n")
    write_source(ANALYTIC / f"BrunPowerRegistry{h}.lean", lean_source(h, registry))
    write_source(ANALYTIC / f"D9PackedPowerBank{h}.lean", packed_source(str(h), registry))
    write_source(ANALYTIC / f"D9CoarseLevels{h}.lean", f"""import OppermannP2.Analytic.D9TerminalSpatial

namespace OppermannP2.D9Terminal.H{h}

def anchor : Anchor := ⟨{h},{z},{band.y}⟩
private def levelsData : Array ℕ := #[{', '.join(map(str, level_words))}]
def level (i : ℕ) : ℕ := levelsData[i-{band.first_bit}]?.getD 0

end OppermannP2.D9Terminal.H{h}
""")
    support = (ANALYTIC / "D9CoarseProfiles752.lean").read_text()
    support = support.replace("752", str(h)).replace("CompactWidth1932Cutoff333", "Width1932Cutoff282")
    support = support.replace("noClip 333", "noClip 282").replace("i-83", f"i-{band.first_bit}")
    support = support.replace("pilot", "band")
    write_source(ANALYTIC / f"D9CoarseProfiles{h}.lean", support)
    write_source(ANALYTIC / f"D9TerminalNumbers{h}.lean", emit_quarter_numbers(band, record))
    fast_source, fast, grouped_cap = check_table(band, shares)
    if fast < record["fast"]:
        raise ValueError(f"the kernel fast-share total {fast} is too small")
    write_source(ANALYTIC / f"D9RunTableDual{h}.lean", fast_source)
    write_source(archive / "checked-fast-budget.json", json.dumps(dict(
        fast=fast, slow=record["spatial_cap"]-fast, calculated=sum(shares.values()),
        groups_cap=grouped_cap), indent=2)+"\n")
    print(f"{h}: {len(records)} grouped receipts, {len(registry)} powers, charge {total}, fast share ≥ {fast}")


if __name__ == "__main__":
    main()
