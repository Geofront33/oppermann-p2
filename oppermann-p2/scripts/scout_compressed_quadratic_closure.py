#!/usr/bin/env python3
"""Count physical dependencies of early compressed quadratic quotes."""

import argparse
from bisect import bisect_right
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from struct import pack

from check_compressed_quadratic_choices import CHOICE_BYTES, STATE_BYTES


TOP = 34047
ROWS = 416
OFFSETS = (0, 4, 16, 32, 48, 64, 96, 128, 160, 192, 256, 384, 512)


@dataclass(frozen=True)
class Stage:
    score: int
    size: int


def load_stage(path):
    score, size, _ = map(int, path.read_text().splitlines()[0].split())
    if score <= 0 or size <= 0:
        raise ValueError(f"invalid marked stage at {path}")
    return Stage(score, size)


def dependencies(targets, stage):
    return {address+degree*stage.score for address in targets
            for degree in range(min(stage.size, (TOP-address)//stage.score)+1)}


def close(stages, requests, rows):
    scores = [stage.score for stage in stages]
    active = [set() for _ in stages]
    for score, offset in requests:
        latest = bisect_right(scores, score)-1
        if latest < 0:
            raise ValueError(f"score {score} precedes the first marked stage")
        active[latest].update(2373+score+offset+4*(ROWS-1-row) for row in rows)
    for index in range(len(stages)-1, 0, -1):
        active[index-1].update(dependencies(active[index], stages[index]))
    return active


def partition_cost(stages, partitions, rows):
    return [sum(parts) for parts in zip(*(
        [len(block) for block in close(stages, requests, rows)] for requests in partitions),
        strict=True)]


def store_addresses(output, stages, sources, active):
    output.mkdir(parents=True, exist_ok=True)
    files = []
    for stage, source, words in zip(stages, sources, active, strict=True):
        stem = f"stage{stage.score}"
        addresses = sorted(words)
        address_file = output / f"{stem}-addresses.bin"
        address_file.write_bytes(pack(f"<{len(addresses)}H", *addresses))
        files.append(address_file)
        for kind, stride, native_name in (("state", STATE_BYTES, "checkpoint.bin"),
                                          ("choices", CHOICE_BYTES, "offer-choices.bin")):
            raw = (source.parent / native_name).read_bytes()
            if len(raw) != (TOP+1)*stride:
                raise ValueError(f"incomplete {kind} at stage {stage.score}")
            path = output / f"{stem}-{kind}.bin"
            path.write_bytes(b"".join(raw[stride*s:stride*(s+1)] for s in addresses))
            files.append(path)
        group_file = output / f"{stem}-group.txt"
        copyfile(source, group_file)
        files.append(group_file)
    (output / "SHA256SUMS").write_text("".join(
        f"{sha256(path.read_bytes()).hexdigest()}  {path.name}\n" for path in sorted(files)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", type=Path, nargs="+", help="ordered group.txt from each consecutive native export")
    parser.add_argument("--row-start", type=int, default=0)
    parser.add_argument("--row-stop", type=int, default=ROWS)
    parser.add_argument("--offset", type=int, action="append", help="defaults to all thirteen supported offsets")
    parser.add_argument("--final-only", action="store_true")
    parser.add_argument("--export", type=Path, help="store the archived words for the merged closure")
    args = parser.parse_args()
    stages = [load_stage(path) for path in args.group]
    if any(left.score >= right.score for left, right in zip(stages, stages[1:])):
        parser.error("the group scores must be strictly increasing")
    if not 0 <= args.row_start < args.row_stop <= ROWS:
        parser.error("the row range must lie inside the compressed band")
    offsets = tuple(args.offset) if args.offset else OFFSETS
    if any(offset not in OFFSETS for offset in offsets):
        parser.error("use supported offsets only")
    if args.final_only:
        scores = [stages[-1].score]
    else:
        scores = list(range(stages[0].score, stages[-1].score+1))
    if 2373+scores[-1]+max(offsets)+4*(ROWS-1-args.row_start)>TOP:
        parser.error("the query range exceeds the physical table")
    rows = range(args.row_start, args.row_stop)
    requests = [(score, offset) for score in scores for offset in offsets]
    merged = close(stages, requests, rows)
    by_offset = partition_cost(stages, [[(score, offset) for score in scores] for offset in offsets], rows)
    by_score = partition_cost(stages, [[(score, offset) for offset in offsets] for score in scores], rows)
    separate = partition_cost(stages, [[request] for request in requests], rows)
    print(f"{len(rows)*len(requests)} direct requests, {len(scores)} score(s), {len(offsets)} offset(s)")
    print("score,size,union,union_width,span_density,split_offsets,split_scores,split_both")
    for stage, words, split_offset, split_score, split_both in zip(stages, merged, by_offset, by_score, separate, strict=True):
        width = max(words)-min(words)+1 if words else 0
        density = len(words)/width if width else 0
        print(f"{stage.score},{stage.size},{len(words)},{width},{density:.6f},{split_offset},{split_score},{split_both}")
    distinct = sum(map(len, merged))
    hard_already = sum(3974+4*index in merged[0] for index in range(544))
    print(f"total,,{distinct},,,{sum(by_offset)},{sum(by_score)},{sum(separate)}")
    print(f"stage {stages[0].score} already in checked first column: {hard_already}/{len(merged[0])}")
    if args.export:
        store_addresses(args.export, stages, args.group, merged)


if __name__ == "__main__":
    main()
