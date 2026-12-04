"""Propose the lower-sieve and harmonic inputs for the first D9 pair ledger."""

import argparse
import os
import subprocess
from itertools import groupby
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, Q, build_programs


PROJECT = Path(__file__).resolve().parent
CERTIFICATE = PROJECT / 'data/first-d9-analytic-pairs.tsv'
PLANS = PROJECT / 'data/first-d9-analytic-orders.tsv'
SUPPORT = PROJECT / 'data/first-d9-analytic-support.tsv'


def archive():
    path = PROJECT / 'data/first-d9-pair-words.tsv'
    return {(p, q): (max(coarse, fine), analytic)
            for p, q, coarse, fine, analytic in (map(int, line.split()) for line in path.read_text().splitlines())}


def certificates(program):
    response = subprocess.check_output([program, '--locate-primes-support'], input='1956 190 955\n', text=True)
    a, z, y, *words = response.split()
    if (a, z, y) != ('1956', '190', '955'):
        raise ValueError('unexpected analytic cell')
    archived = archive()
    chosen = []
    support = []
    seen = set()
    for word in words:
        parts = word.split(':')
        p, q, credit, cut, gap, harmonic, level, penalty, error, spatial = map(int, parts[:10])
        density = tuple(tuple(map(int, entry.split(','))) for entry in parts[10:])
        if len(density) != 15 or any(not (0 <= source <= 3 and 0 <= value <= (623*Q+999)//1000)
                                     for source, value in density):
            raise ValueError(f'invalid support certificate at {(p, q)}')
        if (p, q) in seen or not (47 <= p < q and cut == 4*(p+1) and gap == 1002-cut-4*(q+1)):
            raise ValueError(f'invalid analytic box {(p, q)}')
        seen.add((p, q))
        physical, expected = archived[p, q]
        if credit != expected or (harmonic*(Q-error)//Q-spatial)*gap//955 != credit:
            raise ValueError(f'analytic word differs at {(p, q)}')
        if p <= 61 and credit > physical:
            chosen.append((p, q, cut, gap, harmonic, level, penalty, error, spatial, credit))
            support.append((p, q, density))
    if seen != {key for key, (_, analytic) in archived.items() if analytic}:
        raise ValueError('analytic box coverage differs from archive')
    return chosen, support


def order_plan(program, width):
    result = [f'width\t{width}']
    for penalty in (0, 16):
        response = subprocess.check_output([program, '--orders', str(penalty), str(width)], text=True)
        header, *rows = response.splitlines()
        if header != f'orders\t{penalty}\t{width}\t248' or len(rows) != 248:
            raise ValueError('unexpected order dimensions')
        for v, row in enumerate(rows, 1):
            score, lower, upper = row.split('\t')
            if int(score) != v or len(lower) != width or len(upper) != width:
                raise ValueError('unexpected order row')
            lanes = []
            for sign, lane in enumerate((lower, upper)):
                runs = []
                start = 0
                for tag, group in groupby(lane):
                    tag = int(tag, 32)
                    length = len(list(group))
                    if tag and not (tag <= 18 and (tag-1)*v <= start and tag % 2 == sign):
                        raise ValueError('illegal sieve order in candidate plan')
                    runs.append(f'{length}:{tag}')
                    start += length
                lanes.append(','.join(runs))
            result.append(f'{penalty}\t{v}\t' + '\t'.join(lanes))
    return '\n'.join(result) + '\n'


def replay(work, source_archive, write):
    source = build_programs(work, source_archive, ())
    program = work / 'dyadic_profile_pairs'
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                    '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=signed-integer-overflow',
                    '-DOP_WEIGHTED_SUPPORT', '-I', source, PROJECT / 'dyadic_profile_pairs.cpp',
                    '-o', program], check=True)
    rows, support = certificates(program)
    width = max(row[5] for row in rows) + 1
    candidate_words = ''.join('\t'.join(map(str, row)) + '\n' for row in rows)
    plans = order_plan(program, width)
    support_words = ''.join(f'{p}\t{q}\t' + '\t'.join(f'{kind},{value}' for kind, value in density) + '\n'
                            for p, q, density in support)
    for path, proposed in ((CERTIFICATE, candidate_words), (PLANS, plans), (SUPPORT, support_words)):
        if write:
            path.write_text(proposed, encoding='utf-8')
        elif path.read_text(encoding='utf-8') != proposed:
            raise ValueError(f'archived proposals differ in {path.name}')
    physical = archive()
    gain = sum(row[-1] - physical[row[:2]][0] for row in rows)
    print(f'{len(rows)} improving boxes through cutoff 248, width {width}, proposed gain {gain}.')
    print('Support entries by ordinary, half deficit, full deficit, and squarefree:',
          *(sum(source == kind for _, _, row in support for source, _ in row) for kind in range(4)))
    print('Largest box (p, q, cut, gap, harmonic, level, penalty, error, spatial, credit):',
          *max(rows, key=lambda row: row[-1] - physical[row[:2]][0]))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=ARCHIVE)
    parser.add_argument('--write', action='store_true', help='write the proposed data')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='oppermann-d9-analytic-pairs-') as tmp:
        replay(Path(tmp), args.archive.resolve(), args.write)
