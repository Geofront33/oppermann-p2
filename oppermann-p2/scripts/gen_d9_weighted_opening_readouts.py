#!/usr/bin/env python3
"""Emit the two physical readout modules for a weighted opening."""

import argparse
import json
from pathlib import Path
from struct import iter_unpack

from gen_d9_cutoff333_band import write_source
from gen_d9_quarter282_band import emit_quarter_numbers
from gen_terminal_bands import ANALYTIC, Band


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("readout", type=Path)
    parser.add_argument("--stop-score", type=int)
    parser.add_argument("--tag")
    args = parser.parse_args()
    data = json.loads(args.readout.read_text())
    opening = json.loads((args.archive / "opening.json").read_text())
    height = opening["height"]
    tag = args.tag or str(height)
    stop = args.stop_score or data["score"]+1
    if stop <= data["score"]:
        raise ValueError("the stop score must exceed the readout score")
    band = Band(height, height+1, data["cutoff"], data["trim"], 1, 384)
    levels = [j for (j,) in iter_unpack("<H", (args.archive / "levels.bin").read_bytes())]
    checked_bits = list(range(band.first_bit, band.split))
    if len(levels) != len(checked_bits) or [row[0] for row in data["charges"]] != checked_bits:
        raise ValueError("expected one level and one charge for every marked bit")
    level_source = ", ".join(map(str, levels))
    write_source(ANALYTIC / f"D9CoarseLevels{tag}.lean", f"""import OppermannP2.Analytic.D9TerminalSpatial

namespace OppermannP2.D9Terminal.H{tag}

def anchor : Anchor := ⟨{height},{band.z},{band.y}⟩
private def levelsData : Array ℕ := #[{level_source}]
def level (i : ℕ) : ℕ := levelsData[i-{band.first_bit}]?.getD 0

end OppermannP2.D9Terminal.H{tag}
""")
    charges = [row[1] for row in data["charges"]]
    groups = [sum(charges[i:i+32]) for i in range(0, len(charges), 32)]
    if sum(groups) != data["harmonic"]:
        raise ValueError("incorrect harmonic total")
    record = dict(stop_score=stop, harmonic_groups=groups,
                  harmonic=data["harmonic"], spatial_exact=data["spatial"])
    source = emit_quarter_numbers(band, record)
    source = source.replace(f"D9CoarseLevels{height}", f"D9CoarseLevels{tag}").replace(
        f"D9Terminal.H{height}", f"D9Terminal.H{tag}")
    write_source(ANALYTIC / f"D9TerminalNumbers{tag}.lean", source)


if __name__ == "__main__":
    main()
