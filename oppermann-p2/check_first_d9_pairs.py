"""Replay the physical prime-pair boxes in the first D9 cell."""

import argparse
import mmap
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, build_programs, write_lanes
from check_dyadic_coarse import MASTER, WIDTH
from check_dyadic_fine import fine_physical_refunds
from check_dyadic_pair import TOP, physical_refunds
from check_dyadic_profile import MINIMUM_Z, RATIO, lower_mass, profile_refunds


A, Z, J, Y = 1956, 190, 1957, 955
EXPECTED_PHYSICAL = 254767291898
EXPECTED_FULL = 330488072374


def pair_boxes(work, archive, include_analytic):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors'))
    path = write_lanes(work, MASTER, WIDTH, Z, TOP)
    offset = 2 * (MASTER - A) + 16
    cumulative = [0] * (MINIMUM_Z + 1)
    for v in range(MINIMUM_Z + 1, WIDTH // 4 + 1):
        cumulative.append(cumulative[-1] + lower_mass(v))
    with path.open('rb') as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != (TOP - Z + 1) * 2 * WIDTH * 8:
            raise ValueError('wrong number of cofactor lanes')
        with memoryview(data).cast('Q') as words:
            quarter = physical_refunds(words, cumulative, Z, offset, J, Z, Y, RATIO)
            fine = fine_physical_refunds(words, Z, offset, J, Z, Y)
    analytic = {}
    if include_analytic:
        analytic = profile_refunds(work, source, {A: (A, Z, Y)}, locate_primes=True,
                                   weighted_support=True)[A]
    keys = quarter.keys() | fine.keys() | analytic.keys()
    return [(p, q, quarter.get((p, q), 0), fine.get((p, q), 0), analytic.get((p, q), 0))
            for p, q in sorted(keys)
            if quarter.get((p, q), 0) or fine.get((p, q), 0) or analytic.get((p, q), 0)]


def report(rows, include_analytic):
    quarter_total = sum(q for _, _, q, _, _ in rows)
    fine_total = sum(f for _, _, _, f, _ in rows)
    physical = sum(max(q, f) for _, _, q, f, _ in rows)
    if physical != EXPECTED_PHYSICAL:
        raise ValueError(f'physical refund changed to {physical}')
    print(f'Quarter total {quarter_total}, fine total {fine_total}, physical maximum total {physical}.')
    print(f'{sum(bool(q or f) for _, _, q, f, _ in rows)} nonzero physical boxes.')
    if include_analytic:
        full = sum(max(q, f, h) for _, _, q, f, h in rows)
        if full != EXPECTED_FULL:
            raise ValueError(f'full refund changed to {full}')
        best = max(rows, key=lambda row: row[4] - max(row[2], row[3]))
        print(f'{sum(h > max(q, f) for _, _, q, f, h in rows)} improving analytic boxes, gain {full - physical}.')
        print(f'Maximum analytic gain {best[4] - max(best[2], best[3])} in the box {best[:2]}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=ARCHIVE)
    parser.add_argument('--analytic', action='store_true', help='also price the analytic boxes')
    parser.add_argument('--write-boxes', type=Path, help='write the untrusted box proposals')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='oppermann-1956-pairs-') as tmp:
        rows = pair_boxes(Path(tmp), args.archive.resolve(), args.analytic)
    report(rows, args.analytic)
    if args.write_boxes is not None:
        args.write_boxes.write_text(''.join('\t'.join(map(str, row)) + '\n' for row in rows), encoding='utf-8')
