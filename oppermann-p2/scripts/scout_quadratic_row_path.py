#!/usr/bin/env python3
"""Find a shortest full score cover among exactly repriced wide intervals."""

import argparse
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_quadratic_rebate800_wide_rows import check, reuse_archived_routes, source_for_intervals
from gen_quadratic_checkpoint_fees import price, write_receipts
from scout_quadratic_phase_merge import profile, substitute
from scout_quadratic_rebate800_endpoints import ARCHIVE
from scout_quadratic_rebate800_group_merge import NATIVE_INPUTS, rebate800_header


ORDINARY = ARCHIVE / 'ordinary-two'
CUBIC_PROFILE = '1600:1,2048:2,2816:4,3200:4,6400:8'
ARCHIVED_PROFILE = '1600:1,2816:4,3200:4,6400:8'
ENDPOINTS = (29504, 31296)


def intervals(path):
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines() if line]
    boxes = [row[:2] for row in rows]
    if (not boxes or (boxes[0][0], boxes[-1][1]) != ENDPOINTS
            or any(lo >= hi for lo, hi in boxes)
            or any(hi != next_lo for (_, hi), (next_lo, _) in zip(boxes, boxes[1:]))):
        raise ValueError('the basis rows do not cover the finite bridge')
    return boxes


def proposals(boxes, max_width, speculative):
    # Contiguous unions of the original rows preserve their certified geometry.
    cutpoints = [boxes[0][0], *(hi for _, hi in boxes)]
    result = set(boxes)
    for i, left in enumerate(cutpoints):
        for right in cutpoints[i+1:i+5]:
            if right-left <= max_width:
                result.add((left, right))
    if speculative:
        # A second grid offers small realignments, especially near a change of width.
        for fraction in (4, 5, 6):
            y = cutpoints[0]
            j = 0
            while y < cutpoints[-1]:
                while y >= cutpoints[j+1]:
                    j += 1
                baseline = cutpoints[j+1]-cutpoints[j]
                width = min(max_width, max(baseline+1, (fraction*baseline+2)//4))
                # Allow return to the basis as well as staying on the alternative grid.
                nearest = sorted(cutpoints[j+1:j+7], key=lambda k: abs(k-y-width))[:2]
                result.update((y, z) for z in nearest if y < z <= y+max_width)
                end = min(cutpoints[-1], y+width)
                result.add((y, end))
                # Switch from the basis to this alternative grid.
                start = cutpoints[j]
                if start < end <= start + max_width:
                    result.add((start, end))
                y = end
    return sorted(result)


def reprice(rows, schedule, cubic, checkpoint, tight_variation):
    with TemporaryDirectory(prefix='oppermann-quadratic-row-path-') as directory:
        work = Path(directory)
        source = NATIVE_INPUTS / 'terminal.cpp'
        code = source_for_intervals(source, rows)
        if tight_variation:
            code = substitute(code, 'ceildiv(nextFee - fee, 12001);',
                              'ceildiv(nextFee - fee, k + 1 < 5120 ? 12001 : 32000);')
        if checkpoint:
            code = reuse_archived_routes(code, checkpoint)
            for name in ('affine-head-bands.bin', 'common-tail-runs.bin'):
                (work / name).symlink_to(ORDINARY / name)
            for width in (1, 4):
                (work / f'old-tail-{width}.bin').symlink_to(ARCHIVE / f'tail-{width}.bin')
        native = work / 'terminal.cpp'
        native.write_text(code)
        (work / 'terminal_sieve.hpp').write_text(rebate800_header(source, cubic))
        (work / 'lean-hard.bin').symlink_to(NATIVE_INPUTS / 'lean-hard.bin')
        worker = work / 'terminal'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent), native,
                        '-o', worker], check=True)
        phase_words = [str(value) for pair in schedule for value in pair]
        result = subprocess.run([worker, '1', '7440', '128', '0', *phase_words], cwd=work,
                                capture_output=True, text=True)
        records = [tuple(map(int, line[4:].split())) for line in result.stderr.splitlines() if line.startswith('row ')]
        if result.returncode not in (0, 1) or [row[:2] for row in records] != rows:
            raise RuntimeError(result.stderr[-4000:])
        stages, = [int(line.split()[1]) for line in result.stderr.splitlines() if line.startswith('stages ')]
        for lo, hi, gross, square, marked, margin in records:
            if margin != gross - square - marked:
                raise ValueError(f'inconsistent directed arithmetic for {(lo, hi)}')
        return stages, records


def shortest_cover(ledger, reserve):
    # Directed edges go to strictly higher scores. Prefer a larger bottleneck
    # margin whenever two paths have the same number of rows.
    start, end = ENDPOINTS
    lengths = {start: 0}
    bottlenecks = {start: float('inf')}
    predecessor = {}
    for row in ledger:
        lo, hi, *_ = row
        margin = row[-1]
        if margin < reserve or lo not in lengths:
            continue
        count = lengths[lo]+1
        bottleneck = min(margin, bottlenecks[lo])
        if hi not in lengths or (count, -bottleneck) < (lengths[hi], -bottlenecks[hi]):
            lengths[hi] = count
            bottlenecks[hi] = bottleneck
            predecessor[hi] = row
    cover = []
    while end in predecessor:
        cover.append(predecessor[end])
        end = cover[-1][0]
    return cover[::-1] if end == start else []


def share_cover(cover, schedule, output, reserve):
    boxes = [row[:2] for row in cover]
    widths = [(lo, hi, hi-lo) for lo, hi in boxes]
    with redirect_stdout(StringIO()):
        check(NATIVE_INPUTS / 'terminal.cpp', NATIVE_INPUTS / 'lean-hard.bin', schedule,
              widths, None, True, False, 128, output)
    groups, tails, records = price(output, reserve, boxes)
    write_receipts(output, groups, tails, records)
    weakest = min(records, key=lambda r: r['margin'])
    print(json.dumps(dict(head_panels=len(groups), tail_widths=len(tails), shared_minimum=weakest)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--existing-routes', action='store_true', help='reuse the checked 2336-stage geometry')
    parser.add_argument('--adjacent-only', action='store_true', help='only check unions of basis rows')
    parser.add_argument('--basis', type=Path, help='override the basis interval ledger')
    parser.add_argument('--fixed-cover', action='store_true', help='reprice only the rows of the supplied cover')
    parser.add_argument('--phases', type=profile, default=None, help='override the cubic schedule')
    parser.add_argument('--widths', type=int, nargs='+', help='restrict the allowed interval widths')
    parser.add_argument('--reserve', type=int, default=1)
    parser.add_argument('--tight-variation', action='store_true', help='use the refined lower error bound from score 5120')
    parser.add_argument('--output', type=Path, help='write the selected cover here')
    parser.add_argument('--ledger', type=Path, help='write the full repriced candidate ledger here')
    parser.add_argument('--shared-proof', type=Path, help='export the selected archived-route cover and price shared fees')
    parser.add_argument('--shared-reserve', type=int, default=100_000)
    args = parser.parse_args()
    if min(args.reserve, args.shared_reserve) < 1 or (args.existing_routes and args.phases):
        parser.error('the reserve must be positive and archived routes use their original schedule')
    if args.shared_proof and (not args.existing_routes or args.tight_variation):
        parser.error('the shared-fee exporter uses the original archived routes and variation bound')
    cubic = not args.existing_routes
    schedule = args.phases or profile(CUBIC_PROFILE if cubic else ARCHIVED_PROFILE)
    basis = args.basis or (ORDINARY / ('wide-row-cubic1952-margins.tsv' if cubic else 'wide-row-checkpoint128-margins.tsv'))
    boxes = intervals(basis)
    candidates = boxes if args.fixed_cover else proposals(boxes, 64 if cubic else 48, not args.adjacent_only)
    if args.widths is not None:
        allowed = set(args.widths)
        candidates = [(lo, hi) for lo, hi in candidates if hi-lo in allowed]
    print(f'{len(candidates)} candidate intervals proposed from {len(boxes)} basis intervals', flush=True)
    stages, records = reprice(candidates, schedule, cubic, None if cubic else 128, args.tight_variation)
    selected = shortest_cover(records, args.reserve)
    summary = dict(stages=stages, basis=len(boxes), candidates=len(records), reserve=args.reserve,
                   tight_variation=args.tight_variation,
                   rows=len(selected), minimum=min(selected, key=lambda row: row[-1]) if selected else None)
    print(json.dumps(summary), flush=True)
    for path, rows in ((args.output, selected), (args.ledger, records)):
        if path:
            path.write_text(''.join('\t'.join(map(str, row))+'\n' for row in rows))
    if not selected:
        raise SystemExit(1)
    if args.shared_proof:
        share_cover(selected, schedule, args.shared_proof, args.shared_reserve)


if __name__ == '__main__':
    main()
