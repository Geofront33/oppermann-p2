#!/usr/bin/env python3
"""Choose archived affine endpoints with a common fee over runs of wide rows."""

import argparse
from bisect import bisect_right
from pathlib import Path
from struct import Struct, iter_unpack

FIRST_SCORE = 1600
STOP_SCORE = 8193
TOP = 34047
ARCHIVE = (
    Path(__file__).resolve().parents[1]
    / "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two"
)
PACKAGE = "HalfTerminalQuadraticRebate800WideHeadQuotes"
HEAD_HEADER = Struct("<HH")
ENDPOINT = Struct("<HHHqq")


def columns(data):
    cursor = 0
    for expected in range(FIRST_SCORE, STOP_SCORE):
        score, length = HEAD_HEADER.unpack_from(data, cursor)
        if score != expected or not 1 <= length <= 544:
            raise ValueError(f"invalid archived head column at score {expected}")
        cursor += HEAD_HEADER.size
        column = [
            ENDPOINT.unpack_from(data, cursor + ENDPOINT.size * index)[2:]
            for index in range(length)
        ]
        cursor += length * ENDPOINT.size
        yield score, column
    if cursor != len(data):
        raise ValueError("unread bytes after the last head column")


def panel_runs(score, points, lower, upper, first, stop, fee):
    """Cover the panel by taking the longest valid run at the first open row."""
    while first < stop:
        origin = 33537 - lower[first] + score
        best_stop, best_index = first, None
        for index, (address, hard, marked) in enumerate(points):
            if not origin <= address <= TOP:
                continue
            intercept = marked + (address - 33137 - score) * hard
            slope = fee - hard
            if intercept > (upper[first] - 400) * slope:
                continue
            if slope >= 0:
                candidate = stop
            else:
                largest_upper = 400 + (-intercept) // (-slope)
                candidate = bisect_right(upper, largest_upper, first, stop)
            if candidate > best_stop:
                best_stop, best_index = candidate, index
            if best_stop == stop:
                break
        if best_index is None:
            raise ValueError(f"no endpoint fits row {first} at score {score}")
        yield best_stop, best_index
        first = best_stop


def join_proofs(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"HeadQuoted.append ({join_proofs(names[:mid])}) ({join_proofs(names[mid:])})"


def write_lean(project, leaf_size, shard_size):
    module_root = project / "OppermannP2"
    shards = module_root / (PACKAGE + "Parts")
    shards.mkdir(parents=True, exist_ok=True)
    scope = "namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows"
    names = []
    for part, first in enumerate(range(FIRST_SCORE, STOP_SCORE, shard_size)):
        stop = min(first + shard_size, STOP_SCORE)
        lines = [
            "import OppermannP2.HalfTerminalQuadraticRebate800WideHeadRuns",
            "",
            scope,
            "",
            "set_option Elab.async false",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 60000",
            "set_option exponentiation.threshold 2000000",
            "",
        ]
        keys = []
        for lo in range(first, stop, leaf_size):
            hi = min(lo + leaf_size, stop)
            keys.append(f"quoted{lo}")
            lines.extend([
                f"private theorem {keys[-1]} : HeadQuoted {lo} {hi} :=",
                f"  HeadQuoted.of_fast_slice (columns := wideHeadRuns% {lo},{hi-lo}) "
                "(by decide +kernel) (by decide +kernel)",
                "",
            ])
        names.append(f"headQuotedPart{part}")
        lines.extend([
            f"theorem {names[-1]} : HeadQuoted {first} {stop} :=",
            f"  {join_proofs(keys)}",
            "",
            "end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows",
            "",
        ])
        (shards / f"Part{part}.lean").write_text("\n".join(lines))
    lines = [
        *(f"import OppermannP2.{PACKAGE}Parts.Part{i}" for i in range(len(names))),
        "",
        scope,
        "",
        f"theorem verifiedHeadQuotes : HeadQuoted {FIRST_SCORE} {STOP_SCORE} :=",
        f"  {join_proofs(names)}",
        "",
        "#print axioms verifiedHeadQuotes",
        "",
        "end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows",
        "",
    ]
    (module_root / f"{PACKAGE}.lean").write_text("\n".join(lines))
    print(f"Generated {len(names)} Lean head receipt shards")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--emit-lean", type=Path, metavar="PROJECT",
                        help="also emit Lean receipt modules into this project")
    parser.add_argument("--leaf-size", type=int, default=32)
    parser.add_argument("--shard-size", type=int, default=512)
    arguments = parser.parse_args()
    if not 0 < arguments.leaf_size <= arguments.shard_size:
        parser.error("require 0 < leaf-size ≤ shard-size")
    archive = arguments.archive
    prices = archive / "wide-checkpoint128"
    intervals = [
        tuple(map(int, line.split()[:2]))
        for line in (archive / "wide-row-checkpoint128-margins.tsv").read_text().splitlines()
    ]
    lower, upper = map(list, zip(*intervals))
    stops = [int(line) for line in (prices / "panel-stops.tsv").read_text().splitlines()]
    if not stops or stops[-1] != len(intervals) or stops != sorted(set(stops)):
        raise ValueError("invalid shared price panels")
    panel_fees = [value for (value,) in iter_unpack("<Q", (prices / "head-tapes.bin").read_bytes())]
    score_count = STOP_SCORE - FIRST_SCORE
    if len(panel_fees) != len(stops) * score_count:
        raise ValueError("incorrect size for shared head prices")
    num_runs = 0
    output = bytearray()
    for score, points in columns((archive / "affine-head-bands.bin").read_bytes()):
        runs = []
        for panel, (start, stop) in enumerate(zip([0, *stops], stops)):
            fee = panel_fees[panel * score_count + score - FIRST_SCORE]
            runs.extend(panel_runs(score, points, lower, upper, start, stop, fee))
        output.extend(len(runs).to_bytes(2, "little"))
        for stop, index in runs:
            output.extend(HEAD_HEADER.pack(stop, index))
        num_runs += len(runs)
    (prices / "head-runs.bin").write_bytes(output)
    print(f"{num_runs:,} endpoint runs for {len(intervals) * score_count:,} row-score quotes")
    if arguments.emit_lean:
        write_lean(arguments.emit_lean, arguments.leaf_size, arguments.shard_size)


if __name__ == "__main__":
    main()
