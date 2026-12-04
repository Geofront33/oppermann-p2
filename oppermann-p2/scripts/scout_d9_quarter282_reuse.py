#!/usr/bin/env python3
"""Measure fixed-trim D9 margins with freshly read Z282 refunds."""

import argparse
from fractions import Fraction
from functools import cache
import json
import mmap
from pathlib import Path

from gen_terminal_bands import PROJECT, Q, WIDTH, ceil, prime_mass_prefix, weighted


Z = 282
SLOW = Fraction(9371, 10000)
FAST = Fraction(8974, 10000)
MASS = prime_mass_prefix(212)
ARCHIVE = PROJECT / "data/d9-dual-quarter282"


def score_offset(score):
    return 2*(14432-score)+16


def read_words(lanes, score, trim):
    offset = 4*ceil(score_offset(score), 4)+2*(Z-212)*WIDTH
    rough = Q-lanes[offset+WIDTH]
    first = 4*((trim+3)//4-21)+1
    late = sum(
        ceil(weighted(4*(v-1), 4*v, trim)*(Q+lanes[offset+4*v]), Q)
        for v in range(first, trim+1)
    )
    return rough, late


def refund(lanes, score, trim, left_step, top):
    offset = score_offset(score)
    ceiling = score+1
    cap = min((WIDTH-1-offset)//4, ceiling-trim-1)
    norm = 27**4
    total = 0
    for start in range(Z, top, left_step):
        left = min(start+left_step, top)
        if 2*left > cap:
            break
        lo_mass = MASS[left]-MASS[start]
        base = 4*ceil(offset, 4)+(2*(left-212)+1)*WIDTH
        denom = Q**2*left*(norm+11)*trim
        for right in range(left, cap-left+1):
            err = lanes[base+4*(left+right)]
            if err >= Q:
                continue
            hi_mass = max(0, lo_mass-1) if right == left else MASS[right]-MASS[right-1]
            total += (lo_mass*hi_mass*(Q-err)*Z*norm*(ceiling-trim-left-right)
                      // (denom*(2 if right == left else 1)))
    return total


def diagnose(lanes, height, next_height):
    archive = json.loads((ARCHIVE / str(height) / "endpoints.json").read_text())
    trim, total, fast, harmonic, rounding = (
        archive[name] for name in ("trim", "spatial_cap", "fast", "harmonic", "rounding")
    )
    anchor = 4*height

    @cache
    def read_credit(score, left_step=1, top=384):
        return refund(lanes, score, trim, left_step, top)

    @cache
    def charges(score):
        if not 2*trim <= score+1 < 3*trim or score+1 > Z+2*trim:
            return None
        rough, late = read_words(lanes, score, trim)
        delta = score-anchor
        spatial = (total-fast)*SLOW**delta+fast*FAST**delta
        initial = Fraction(rough*(3*trim-score-1), trim)
        credit = read_credit(score)
        margin = initial-harmonic-late-3-rounding-spatial+credit
        return dict(score=score, D1=int(initial), D3=late, D4=harmonic,
                    D5_to_D7=int(spatial), D8=credit, reserve=margin.numerator//margin.denominator)

    stop = next((score for score in range(anchor, 4*next_height+1)
                 if not charges(score) or charges(score)["reserve"] <= 0), 4*next_height)
    closed = archive["stop_score"]
    stale = [row for score in range(closed, 4*next_height+1) if (row := charges(score)) is not None]
    scores = sorted({panel["refund_score"] for panel in archive["panels"]})
    losses = [(a, read_credit(a), read_credit(a, 2), read_credit(a, 1, 360)) for a in scores]
    terminal = charges(stop)
    failure = terminal if terminal is not None and terminal["reserve"] <= 0 else None
    return dict(fresh_reach=stop, first_failure=failure,
                worst_after_archive=min(stale, key=lambda row: row["reserve"], default=None),
                refund_losses=losses,
                fresh_cells=[charges(score) for score in range(closed, min(stop+1, closed+20))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lanes", type=Path)
    args = parser.parse_args()
    with args.lanes.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as table:
        with memoryview(table).cast("Q") as lanes:
            result = {a: diagnose(lanes, a, b) for a, b in [(651, 680), (680, 704), (704, 738), (738, 744)]}
    (ARCHIVE / "reuse-diagnostics.json").write_text(json.dumps(result, indent=2)+"\n")


if __name__ == "__main__":
    main()
