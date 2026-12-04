"""Replay the half-interval D9 certificate for heights [651, 1837)."""

import mmap
import os
import runpy
import subprocess
import sys
from dataclasses import dataclass
from functools import cache
from itertools import chain
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, Q, build_programs, write_lanes


START, WHOLE_HEIGHT_START, END = 651, 955, 1837
MASTER, WIDTH, FIRST, LAST = 7344, 14737, 212, 820
REFINEMENTS = ((32, 128), (16, 64), (8, 32), (4, 16), (2, 8), (1, 4), (1, 2), (1, 1))
PATCH = Path(__file__).resolve().with_name('dyadic-coarse-half.patch')
EXPECTED_MINIMA = [(1263374953, 2615), (269493356, 4232)]


@dataclass(frozen=True)
class Row:
    anchor: int
    z: int
    y: int
    model: int
    error: int
    top: int
    meshes: tuple


def read_rows(work, source):
    choices = source / 'choices'
    front = subprocess.check_output([work / 'coarse_front', choices], text=True)
    fronts = {a: (m, e) for a, m, e in (map(int, line.split()) for line in front.splitlines())}
    strides = {h: (dp, dq) for h, dp, dq in (
        map(int, line.split()) for line in (choices / 'middle-mesh.txt').read_text().splitlines()
    )}
    rows = []
    for a, b, z, y in (map(int, line.split()) for line in (choices / 'coarse.txt').read_text().splitlines()):
        if not a < b or not FIRST <= z < LAST:
            raise ValueError(f'invalid journal row {a}')
        height = a // 4
        if a < 4 * WHOLE_HEIGHT_START:
            top, meshes = 515, ((1, 1),)
        elif height == WHOLE_HEIGHT_START:
            top, meshes = 515, ((1, 2),)
        elif height < 1074:
            top, meshes = 545, (strides[height],) + REFINEMENTS
        elif height < 1825:
            top, meshes = LAST, (strides[height],)
        else:
            top, meshes = LAST, ((32, 128),)
        model, error = fronts[a]
        if min(model, error) < 0 or not z < top:
            raise ValueError(f'invalid model bounds at quarter-score {a}')
        rows.append(Row(a, z, y, model, error, top, meshes))
    if any(first.anchor >= second.anchor for first, second in zip(rows, rows[1:])):
        raise ValueError('journal rows are out of order')
    return rows


@cache
def quarter_decay(delta):
    """The least integer d satisfying d**32 * 2**(3*delta) >= Q**32."""
    scale = 2**(3*delta)
    target = Q**32
    root = target // scale
    for _ in range(5):
        root = isqrt(root)
    return root + (root**32 * scale < target)


def replay(work, archive):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors'))
    with PATCH.open('rb') as patch:
        subprocess.run(['patch', '-s', '-p1'], cwd=source, stdin=patch, check=True)
    cxx = os.environ.get('CXX', 'c++')
    subprocess.run([cxx, '-std=c++20', '-O3', source / 'coarse_front.cpp',
                    '-o', work / 'coarse_front'], check=True)
    rows = read_rows(work, source)
    lanes_path = write_lanes(work, MASTER, WIDTH, FIRST, LAST)

    terminal = runpy.run_path(str(source / 'terminal.py'))
    up, lower, weighted, mesh = (terminal[name] for name in ('up', 'lower', 'weighted', 'mesh'))
    cumulative = [0]
    for score in range(1, WIDTH // 4 + 1):
        cumulative.append(cumulative[-1] + lower(score))

    minima = [(Q, -1), (Q, -1)]
    quarter_cells = range(4 * START, 4 * WHOLE_HEIGHT_START)
    whole_cells = range(4 * WHOLE_HEIGHT_START, 4 * END, 4)
    with lanes_path.open('rb') as lanes, mmap.mmap(lanes.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != (LAST - FIRST + 1) * 2 * WIDTH * 8:
            raise ValueError('unexpected cofactor table size')
        with memoryview(data).cast('Q') as words:
            for a in chain(quarter_cells, whole_cells):
                whole = a >= 4 * WHOLE_HEIGHT_START
                j = a + (4 if whole else 1)
                offset = 2 * (MASTER - a) + 16
                margin = -Q
                for row in reversed(rows):
                    z, y = row.z, row.y
                    if row.anchor > a or not 2 * y <= j < 3 * y or j > z + 2 * y:
                        continue
                    if offset + 4 * y >= WIDTH:
                        continue
                    upper_start = 2 * (z - FIRST) * WIDTH + offset
                    rough = Q - words[upper_start + WIDTH]
                    if not 0 <= rough <= Q:
                        raise ValueError(f'invalid rough mass at quarter-score {a}')
                    top_marks = sum(
                        up(weighted(v, y) * (Q + words[upper_start + 4 * v]), Q)
                        for v in range(4 * ((y + 3) // 4 - 21) + 1, y + 1)
                    )
                    gross = rough * (Q * (3 * y - j) // y) // Q
                    error = up(row.error * quarter_decay(a - row.anchor), Q)
                    baseline = gross - row.model - error - top_marks - 1
                    for dp, dq in row.meshes:
                        refund, _, _ = mesh(words, cumulative, offset, WIDTH, FIRST, j, z, y, row.top, dp, dq)
                        margin = max(margin, baseline + refund)
                        if margin > 0:
                            break
                    if margin > 0:
                        break
                if margin <= 0:
                    raise ValueError(f'no positive D9 margin at quarter-score {a}: {margin}')
                minima[whole] = min(minima[whole], (margin, a))
    if minima != EXPECTED_MINIMA:
        raise ValueError(f'unexpected minima: {minima}')
    for cells, (minimum, score) in zip((quarter_cells, whole_cells), minima):
        print(f'{len(cells)} cells verified. Least D9 numerator {minimum} at quarter-score {score}.')
    print(f'Both halves certified throughout [{START}, {END}).')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-coarse-') as work:
        replay(Path(work), archive)
