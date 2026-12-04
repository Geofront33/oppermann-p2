"""Replay each half-interval D9 cell in 1837 <= log2(X) < 3608."""

import mmap
import runpy
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_band import ARCHIVE, MASTER, Q, WIDTH, build_programs, write_lanes


START, END = 1837, 3608
EXPECTED_MINIMUM = 31614848904


def replay(work, archive):
    source = build_programs(work, archive, ('wheel_corners', 'cofactors', 'front'))
    choices = source / 'choices'
    rows = [tuple(map(int, line.split()))
            for line in (choices / 'terminal.txt').read_text().splitlines()]
    marked = subprocess.check_output([work / 'front', choices], text=True)
    marked_bounds = {h: (model, error) for h, model, error in
                     (map(int, line.split()) for line in marked.splitlines())}
    if len(rows) != 43 or len(marked_bounds) != len(rows):
        raise ValueError('unexpected number of terminal rows')

    first = min(row[2] for row in rows)
    last = max(row[-1] for row in rows)
    lane_path = write_lanes(work, MASTER, WIDTH, first, last)
    terminal = runpy.run_path(str(source / 'terminal.py'))
    up, lower, weighted, decay, mesh = (terminal[name] for name in
                                        ('up', 'lower', 'weighted', 'decay', 'mesh'))
    cumulative = [0]
    for score in range(1, WIDTH // 4 + 1):
        cumulative.append(cumulative[-1] + lower(score))

    covered = START
    minimum = (Q, -1)
    print('band_start band_end least_margin cell_start')
    with lane_path.open('rb') as lanes, mmap.mmap(lanes.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != (last - first + 1) * 2 * WIDTH * 8:
            raise ValueError('unexpected cofactor table size')
        with memoryview(data).cast('Q') as words:
            for start, end, z, y, dp, dq, top in rows:
                if start != covered or not (start < end <= END and 212 <= z < top <= 1560):
                    raise ValueError(f'invalid band starting at {start}')
                model, original_error = marked_bounds[start]
                if min(model, original_error) < 0:
                    raise ValueError(f'invalid marked-prime bound for {start}')
                mark_weights = [(j, weighted(j, y))
                                for j in range(4 * ((y + 3) // 4 - 21) + 1, y + 1)]
                lane = 2 * (z - first) * WIDTH
                local = (Q, -1)
                for height in range(start, end):
                    score = 4 * (height + 1)
                    offset = 2 * (MASTER - 4 * height) + 16
                    if not 2 * y <= score < 3 * y or score > z + 2 * y:
                        raise ValueError(f'inadmissible score {score}')
                    if not 0 <= offset < offset + 4 * y < WIDTH:
                        raise ValueError(f'invalid cofactor addresses for {height}')
                    rough = Q - words[lane + WIDTH + offset]
                    if not 0 <= rough <= Q:
                        raise ValueError(f'invalid rough mass at {height}')
                    top_marks = sum(up(weight * (Q + words[lane + offset + 4 * j]), Q)
                                    for j, weight in mark_weights)
                    refund, _, _ = mesh(words, cumulative, offset, WIDTH, first,
                                        score, z, y, top, dp, dq)
                    gross = rough * (Q * (3 * y - score) // y) // Q
                    error = up(4 * original_error * decay(height - start), Q)
                    margin = gross - model - error - top_marks - 1 + refund
                    if margin <= 0:
                        raise ValueError(f'nonpositive D9 numerator {margin} at {height}')
                    local = min(local, (margin, height))
                print(start, end, *local)
                minimum = min(minimum, local)
                covered = end
    if covered != END or minimum[0] != EXPECTED_MINIMUM:
        raise ValueError(f'incomplete or changed terminal certificate: {covered}, {minimum}')
    print(f'{END - START} cells certified. Least numerator {minimum[0]} at {minimum[1]}.')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit(f'usage: {sys.argv[0]} [numerical-verification.tar.gz]')
    if sys.byteorder != 'little':
        sys.exit('the journal replay requires a little-endian machine')
    archive = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ARCHIVE
    with TemporaryDirectory(prefix='oppermann-d9-') as work:
        replay(Path(work), archive)
