#!/usr/bin/env python3
"""Recompute the rebate-800 bridge with ordinary hard sieving and the r=2 marked correction."""

import argparse
from bisect import bisect_right
import json
import os
from pathlib import Path
from shutil import copyfile
from struct import iter_unpack, unpack_from
import subprocess
import tempfile

from check_quadratic_compressed_shared import suffix_moments
from check_quadratic_rebate800_fee_envelope import tail_upper
from gen_joint_implicit_centered import centered_term, rounded_up
from scout_quadratic_phase_merge import prepare, substitute
from scout_quadratic_rebate800_endpoints import ARCHIVE, PANELS


GUARD = 839
HEAD = 6593


def simplified_source(source):
    code = prepare(source, [2], 31296)
    start = code.index('void applyOccupied(')
    end = code.index('\nstd::vector<Row> fixedRows()', start)
    code = code[:start] + '''void applyOccupied(const Window &window, Vec &positive, Vec &negative) {
  apply_group(window.factor, positive, negative);
}
''' + code[end:]
    code = substitute(code, '''        else if (degree >= 1)
          upper = std::min(upper, partialUpper + i128(b - a) * addterm(oldP[s + v], block, 1));
        if (a >= b && s + v <= S) {
          const int target = std::min(occupancy * (a - b), a);
          const i64 price = ceildiv(addterm(signedAt(s + v, target, false), block, 1), occupancy);
          upper = std::min(upper, partialUpper + price);
        }
''', '')
    return substitute(code, '''          i128 correction = 0;
          if (j < block.size && a < (j + 1) * b) {
            if (j + 1 > degree)
              continue;
            correction = i128((j + 1) * b - a) * addterm(oldP[s + (j + 1) * v], block, j + 1);
          }''', '''          constexpr i128 correction = 0;
          if (j < block.size && a < (j + 1) * b)
            continue;''')


def head_bounds(work, baseline):
    expected = (baseline / 'head-envelopes.bin').read_bytes()
    actual = (work / 'head-fees.bin').read_bytes()
    if len(actual) != 544 * HEAD * 8:
        raise ValueError('incomplete head fee array')
    worst = max(value - bound
                for row in range(544)
                for value, bound in zip(unpack_from(f'<{HEAD}Q', actual, 8 * HEAD * row),
                                        unpack_from(f'<{HEAD}Q', expected, 8 * HEAD * bisect_right(PANELS, row)),
                                        strict=True))
    if worst > GUARD:
        raise ValueError(f'head envelopes require a guard of at least {worst}')
    return worst


def tail_budget(ledger, work, baseline):
    panels = json.loads((baseline / 'fee-envelopes.json').read_text())['groups']
    head = [group for group in panels for _ in range(group['start'], group['stop'])]
    tail_prices, budgets, routes = [0] * len(ledger), [], {}
    for width, first, last in ((4, 29504, 31168), (1, 31168, 31296)):
        tail = list(iter_unpack('<QI', (work / f'tail-{width}.bin').read_bytes()))
        raw = [value for value, _ in tail]
        routes[width] = [route for _, route in tail]
        base = 8193 - (last-width-first)
        if len(raw) != last-400-8193:
            raise ValueError(f'incomplete tail for width {width}')
        moments = suffix_moments(raw, base)
        for i, (lo, hi, gross, square, _, _) in enumerate(ledger):
            if first <= lo < last:
                start, shift, trim = last-width-lo, lo-first, hi-400
                price = tail_upper(raw, moments, base, start, shift, trim)
                tail_prices[i] = price
                bridge = centered_term(8192, head[i]['seam'], rounded_up(raw[start], trim))
                budgets.append((gross-square-243*GUARD-head[i]['cost']-bridge-price, lo, hi))
    if routes[4][:-3] != routes[1][131:]:
        raise ValueError('the two tails disagree on a common physical route')
    minimum = min(budgets)
    if len(budgets) != len(ledger) or minimum[0] <= 0:
        raise ValueError(f'the shared budgets failed at {minimum}')
    return tail_prices, minimum


def run(source, hard_bank, baseline, archive):
    with tempfile.TemporaryDirectory(prefix='oppermann-ordinary-two-') as directory:
        work = Path(directory)
        native = work / 'terminal.cpp'
        native.write_text(simplified_source(source))
        header = (source.parent / 'terminal_sieve.hpp').read_text()
        (work / 'terminal_sieve.hpp').write_text(substitute(header, 'constexpr int D = -944;', 'constexpr int D = -800;'))
        (work / 'lean-hard.bin').symlink_to(hard_bank)
        worker = work / 'terminal'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent), native, '-o', worker],
                       check=True)
        result = subprocess.run([worker, '1', '7440', '128', '1', '1600', '1', '2816', '4', '3200', '4', '6400', '8'],
                                cwd=work, text=True, capture_output=True)
        if result.returncode != 0:
            raise RuntimeError(result.stderr)
        rows = [line.removeprefix('row ') for line in result.stderr.splitlines() if line.startswith('row ')]
        if len(rows) != 544:
            raise ValueError('incomplete numeric budget array')
        ledger = [tuple(map(int, row.split())) for row in rows]
        print('minimum directed row margin', min(ledger, key=lambda row: row[-1]), flush=True)
        print('head guard', GUARD, 'maximum increase', head_bounds(work, baseline), flush=True)
        tail_prices, minimum = tail_budget(ledger, work, baseline)
        print('minimum shared envelope margin', minimum, flush=True)
        if archive:
            archive.mkdir(parents=True, exist_ok=True)
            for width in (1, 4):
                copyfile(work / f'tail-{width}.bin', archive / f'tail-{width}.bin')
            (archive / 'margins.tsv').write_text('\n'.join(rows)+'\n')
            (archive / 'fee-envelopes.json').write_text(json.dumps(
                dict(guard=GUARD, reserve=minimum[0], tail_prices=tail_prices), indent=2)+'\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='terminal.cpp before the compressed head patch')
    parser.add_argument('hard_bank', type=Path)
    parser.add_argument('--baseline', type=Path, default=ARCHIVE)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    run(args.source.resolve(), args.hard_bank.resolve(), args.baseline, args.output)


if __name__ == '__main__':
    main()
