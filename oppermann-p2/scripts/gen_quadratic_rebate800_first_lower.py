#!/usr/bin/env python3
"""Export the complete first rebate-800 lower channel and its packed terms."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
from struct import pack, unpack
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
BRIDGE = ROOT / 'data/handoff-2026-12-03/quadratic/bridge-to-d9'
ORDINARY = BRIDGE / 'odd-choice-pilot/unit-mark0/unit-mark0-pair.bin'
OUTPUT = BRIDGE / 'rebate800-phase/first-lower.bin'
WIDTH, PHYSICAL, SCORE, Q = 34176, 34048, 1601, 1 << 43
CUT_THREE, CUT_ONE = 27897, 31098


def linear(a, positive, negative):
    return a * positive if a >= 0 else -a * negative


def export(bank, native):
    hard = unpack(f'<{2*PHYSICAL}q', bank.read_bytes())
    ordinary = ORDINARY.read_bytes()
    hard1 = unpack(f'<{2*WIDTH}q', ordinary[:16*WIDTH])
    native_state = (native / 'checkpoint.bin').read_bytes()
    if len(native_state) != 80 * PHYSICAL:
        raise ValueError('incorrect native stage length')
    codes = unpack(f'<{PHYSICAL}I', (native / 'offer-choices.bin').read_bytes())
    group = [tuple(map(int, row.split())) for row in (native / 'group.txt').read_text().splitlines()]
    if group[:2] != [(1601, 4, 4), (Q, Q)]:
        raise ValueError('unexpected first marked group')
    coefficients = group[2:5]

    def seed(s, j):
        if s >= PHYSICAL:
            return 0
        a = (-1)**(j+1) * (33137-s+800*j)
        return linear(a, hard[s], -hard[PHYSICAL+s])

    seeds = [[seed(s, j) for s in range(WIDTH)] for j in range(4)]

    def scale(value, interval):
        return -((-value * interval[value >= 0]) // Q)

    one = [seeds[0][s] + scale(seed(s+SCORE, 1), coefficients[0]) for s in range(WIDTH)]
    three = [one[s] + scale(seed(s+2*SCORE, 2), coefficients[1])
             + scale(seed(s+3*SCORE, 3), coefficients[2]) for s in range(WIDTH)]
    fallback = [linear(s-33137, hard1[s], -hard1[WIDTH+s]) for s in range(WIDTH)]
    lower = [three[s] if s<CUT_THREE else one[s] if s<CUT_ONE else fallback[s] for s in range(WIDTH)]
    for s in range(SCORE, PHYSICAL):
        bits, = unpack('<Q', native_state[80*s+24:80*s+32])
        mark = -(bits // 2) if bits % 2 else bits // 2
        choice = 5 if s<CUT_THREE else 3 if s<CUT_ONE else 1
        if lower[s] != mark or (codes[s] >> 4) % 16 != choice:
            raise ValueError(f'first lower channel differs at {s}')
    data = b''.join(pack(f'<{WIDTH}q', *column) for column in [*seeds,one,three,fallback,lower])
    OUTPUT.write_bytes(data)
    print(PHYSICAL-SCORE, 'live native lower values match', len(data), 'bytes', sha256(data).hexdigest())


def capture(source, bank, work, stage=1):
    from check_compressed_quadratic_choices import instrument
    from scout_quadratic_phase_merge import prepare, substitute

    prepared = work / 'terminal.cpp'
    prepared.write_text(instrument(prepare(source, [2, 3], 31296), stage))
    header = (source.parent / 'terminal_sieve.hpp').read_text()
    (work / 'terminal_sieve.hpp').write_text(substitute(header, 'constexpr int D = -944;', 'constexpr int D = -800;'))
    (work / 'lean-hard.bin').symlink_to(bank.resolve())
    executable = work / 'terminal'
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent.resolve()),
                    prepared, '-o', executable], check=True)
    subprocess.run([executable, '0', '7440', '128', '0', '1600', '1', '2816', '4', '3200', '4', '6400', '8'],
                   cwd=work, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bank', type=Path)
    choices = parser.add_mutually_exclusive_group(required=True)
    choices.add_argument('--native-checkpoint', type=Path)
    choices.add_argument('--native-source', type=Path)
    args = parser.parse_args()
    if args.native_source:
        with TemporaryDirectory(prefix='oppermann-rebate800-first-lower-') as temporary:
            work = Path(temporary)
            capture(args.native_source, args.bank, work)
            export(args.bank, work)
    else:
        export(args.bank, args.native_checkpoint)


if __name__ == '__main__':
    main()
