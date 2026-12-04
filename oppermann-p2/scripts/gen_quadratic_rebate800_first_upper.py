#!/usr/bin/env python3
"""Export the full first upper mark and its packed terms."""

import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack
from tempfile import TemporaryDirectory

from gen_quadratic_rebate800_first_lower import BRIDGE, ORDINARY, PHYSICAL, Q, SCORE, WIDTH, capture, linear


def export(bank, native):
    hard = unpack(f'<{2*PHYSICAL}q', bank.read_bytes())
    hard1 = unpack(f'<{3*WIDTH}q', ORDINARY.read_bytes()[:24*WIDTH])
    state = (native / 'checkpoint.bin').read_bytes()
    if len(state) != 80*PHYSICAL:
        raise ValueError('incorrect native stage length')
    codes = unpack(f'<{PHYSICAL}I', (native / 'offer-choices.bin').read_bytes())
    group = [tuple(map(int, line.split())) for line in (native / 'group.txt').read_text().splitlines()]
    if group[:2] != [(1601, 4, 4), (Q, Q)]:
        raise ValueError('unexpected first marked group')
    coefficients = group[2:6]

    def native_upper(s):
        bits, = unpack('<Q', state[80*s+16:80*s+24])
        return -(bits//2) if bits%2 else bits//2

    def seed(s, j):
        if s >= PHYSICAL:
            return 0
        return linear((-1)**j * (33137-s+800*j), hard[s], -hard[PHYSICAL+s])

    def scale(value, interval):
        return -((-value * interval[value >= 0]) // Q)

    seeds = [[seed(s,j) for s in range(WIDTH)] for j in range(5)]
    two = [seeds[0][s] + sum(scale(seed(s+j*SCORE,j),coefficients[j-1]) for j in (1,2))
           for s in range(WIDTH)]
    four = [two[s] + sum(scale(seed(s+j*SCORE,j),coefficients[j-1]) for j in (3,4))
            for s in range(WIDTH)]
    fallback = [801*(hard[s] if s<PHYSICAL else 0) + linear(32336-s,hard1[s],-hard1[WIDTH+s])
                for s in range(WIDTH)]
    zero = [seeds[0][s] + max(s-32336,0)*(hard1[2*WIDTH+s+SCORE] if s+SCORE<WIDTH else 0)
            for s in range(WIDTH)]
    corner_a, corner_b = (native_upper(s) for s in (29496,29497))
    upper = []
    for s in range(WIDTH):
        if s<26281:
            value, code = four[s],6
        elif s<29496:
            value, code = two[s],4
        elif s==29496:
            value, code = corner_a,9
        elif s==29497:
            value, code = corner_b,8
        elif 32337<=s<32447:
            value, code = zero[s],2
        else:
            value, code = fallback[s],1
        if SCORE<=s<PHYSICAL and (value!=native_upper(s) or codes[s]%16!=code):
            raise ValueError(f'first upper channel differs at {s}')
        upper.append(value)
    raw = b''.join(pack(f'<{WIDTH}q', *column) for column in [*seeds,two,four,fallback,zero,upper])
    (BRIDGE / 'rebate800-phase/first-upper.bin').write_bytes(raw)
    print(PHYSICAL-SCORE, 'live native upper values match', len(raw), 'bytes', sha256(raw).hexdigest())
    print('quadratic corner', corner_a, 'occupied corner', corner_b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bank', type=Path)
    choices = parser.add_mutually_exclusive_group(required=True)
    choices.add_argument('--native-checkpoint', type=Path)
    choices.add_argument('--native-source', type=Path)
    args = parser.parse_args()
    if args.native_source:
        with TemporaryDirectory(prefix='oppermann-rebate800-first-upper-') as temporary:
            work = Path(temporary)
            capture(args.native_source, args.bank, work)
            export(args.bank, work)
    else:
        export(args.bank, args.native_checkpoint)


if __name__ == '__main__':
    main()
