#!/usr/bin/env python3
"""Choose the smallest set of physical readouts for a fixed sharp D9 ledger."""

import argparse
from fractions import Fraction
import json
from pathlib import Path


def best_panels(snapshots, start, stop, rounding):
    opening = snapshots[start]
    spatial, harmonic, trim = (opening[k] for k in ("spatial", "harmonic", "trim"))
    ratio = Fraction(9371, 10000)
    decay = [spatial*ratio**(a-start) for a in range(start, stop)]

    def endpoint(readout, score):
        rough, late, refund = (readout[k] for k in ("rough", "late", "refund"))
        residual = (Fraction(rough*(3*trim-score-1),trim)-harmonic-late+refund
                    -1-rounding-2-decay[score-start])
        return residual.numerator//residual.denominator

    # Each panel holds its three physical words fixed. Its margin is concave
    # in score, so the two endpoint inequalities suffice for the full panel.
    reachable = {start: (0, None, [])}
    for first in range(start, stop):
        if first not in reachable or first not in snapshots:
            continue
        count, prior_reserve, prior_panels = reachable[first]
        readout = snapshots[first]
        first_margin = endpoint(readout, first)
        if first_margin <= 0:
            continue
        for past in range(first+1, stop+1):
            bound = min(first_margin, endpoint(readout, past-1))
            if bound <= 0:
                break
            reserve = bound if prior_reserve is None else min(bound, prior_reserve)
            if past in reachable:
                previous_count, previous_reserve, _ = reachable[past]
                if (count+1,-reserve) >= (previous_count,-previous_reserve):
                    continue
            panel = dict(score=first,past=past,rough=readout["rough"],late=readout["late"],
                         refund=readout["refund"],min_margin=bound)
            reachable[past] = count+1,reserve,prior_panels+[panel]

    end = max(reachable)
    count,reserve,panels = reachable[end]
    return dict(start=start,stop=end,spatial=spatial,rounding=rounding,
                readouts=count,reserve=reserve,panels=panels)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshots", type=Path)
    parser.add_argument("--rounding", type=int, required=True)
    parser.add_argument("--start-score", type=int)
    parser.add_argument("--stop-score", type=int)
    args = parser.parse_args()
    rows=json.loads(args.snapshots.read_text())
    snapshots={row["score"]:row for row in rows if row.get("spatial_score", row["score"]) == row["score"]}
    if not snapshots:
        parser.error("no physical snapshots in the input")
    start = min(snapshots) if args.start_score is None else args.start_score
    stop = max(snapshots)+1 if args.stop_score is None else args.stop_score
    if start not in snapshots or start >= stop or args.rounding < 0:
        parser.error("an opening snapshot and a positive span are required")
    period = [row for a,row in snapshots.items() if start <= a < stop]
    if any((r["trim"],r["harmonic"]) != (period[0]["trim"],period[0]["harmonic"]) for r in period):
        parser.error("all snapshots must use the same harmonic ledger and trim")
    print(json.dumps(best_panels(snapshots,start,stop,args.rounding),indent=2))


if __name__ == "__main__":
    main()
