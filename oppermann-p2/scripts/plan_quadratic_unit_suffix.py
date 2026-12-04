#!/usr/bin/env python3
"""Size moving unit-axis suffixes from the fixed-offset quadratic quote schedule."""

import argparse
import json
from pathlib import Path
from struct import iter_unpack


ROOT = Path(__file__).resolve().parent.parent
TAIL_RUNS = ROOT / "data/handoff-2026-12-03/quadratic/bridge-to-d9/simple-head-and-tail/tail-stage-runs.bin"
LAST_STAGE = 3360
TERMINAL_HIGH = 34047
MACHINE_WIDTH = 34176


def head_slot(score):
    if score <= 2816:
        return score - 1600
    if score <= 3202:
        return 1216 + (score - 2816) // 4
    if score <= 6401:
        return 1312 + (score - 3201) // 2
    return min(LAST_STAGE, 2912 + (score - 6401) // 4)


def stage_level(stage):
    if stage == 0:
        return 0
    if stage <= 1216:
        return 1600 + stage
    if stage <= 1312:
        return 2816 + 4 * (stage - 1216)
    if stage <= 2912:
        return 3201 + 2 * (stage - 1312)
    return 6401 + 4 * (stage - 2912)


def unpadded_words(stage, offset):
    # The signed columns below their active channel threshold carry zero.
    level = stage_level(stage)
    hard_words = 2 * (TERMINAL_HIGH+1 - offset)
    marked_words = 2 * sum(max(0, TERMINAL_HIGH+1 - max(offset, m * level)) for m in range(1, 5))
    return hard_words + marked_words


def offsets(tail_runs):
    requested = [TERMINAL_HIGH] * (LAST_STAGE + 1)
    for score in range(1600, 8193):
        stage = head_slot(score)
        requested[stage] = min(requested[stage], 2373 + score)
    lower = 0
    for upper, stage in iter_unpack("<HH", tail_runs):
        if not lower < upper <= 22503 or stage > LAST_STAGE:
            raise ValueError("invalid shared tail run")
        requested[stage] = min(requested[stage], 10566 + lower)
        lower = upper
    if lower != 22503:
        raise ValueError("incomplete shared tail coverage")

    # A quote assigned to an empty nominal group may read an earlier state.
    # The backward minimum protects it because the earlier cutoff is no larger.
    start = TERMINAL_HIGH
    cutoffs = [0] * len(requested)
    for stage in reversed(range(len(requested))):
        start = min(start, requested[stage])
        cutoffs[stage] = start
    return requested, cutoffs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tail-runs", type=Path, default=TAIL_RUNS)
    parser.add_argument("--out", type=Path, help="write the cutoff and first request for every nominal stage")
    args = parser.parse_args()
    requested, cutoffs = offsets(args.tail_runs.read_bytes())
    full = MACHINE_WIDTH * len(cutoffs)
    moving = sum(MACHINE_WIDTH - cutoff for cutoff in cutoffs)
    print(json.dumps({
        "nominal_states_including_seed": len(cutoffs),
        "sampled_offsets": {stage: cutoffs[stage] for stage in (0, 1, 1216, 1312, 2912, 3359, 3360)},
        "full_lanes": full,
        "moving_lanes": moving,
        "retained_lane_fraction": moving / full,
        "dense_bytes_all_endpoints": 80 * moving,
        "dense_bytes_every_second_endpoint": 80 * sum(MACHINE_WIDTH - cutoff for cutoff in cutoffs[::2]),
        "unpadded_bytes_every_second_endpoint": 8 * sum(unpadded_words(stage, cutoffs[stage])
                                                        for stage in range(0, len(cutoffs), 2)),
        "unpadded_bytes_every_fourth_endpoint": 8 * sum(unpadded_words(stage, cutoffs[stage])
                                                        for stage in range(0, len(cutoffs), 4)),
    }, indent=2))
    if args.out is not None:
        rows = ["stage\tcutoff\tfirst_request"]
        rows.extend(f"{j}\t{offset}\t{requested[j]}" for j, offset in enumerate(cutoffs))
        args.out.write_text("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
