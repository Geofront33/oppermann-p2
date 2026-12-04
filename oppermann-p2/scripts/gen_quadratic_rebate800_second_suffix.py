#!/usr/bin/env python3
"""Verify and store the native no-layer upper branch of the second stage."""

import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack, unpack_from
from tempfile import TemporaryDirectory

from gen_quadratic_rebate800_first_lower import BRIDGE, PHYSICAL, WIDTH, capture


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bank', type=Path)
    parser.add_argument('source', type=Path)
    args = parser.parse_args()
    hard = unpack(f'<{2*PHYSICAL}q', args.bank.read_bytes())
    with TemporaryDirectory(prefix='oppermann-rebate800-second-suffix-') as temporary:
        work = Path(temporary)
        capture(args.source, args.bank, work, 2)
        state = (work/'checkpoint.bin').read_bytes()
        codes = (work/'offer-choices.bin').read_bytes()
        metadata = (work/'group.txt').read_text().splitlines()[0]
        level, size, hits = map(int, metadata.split())
        if level!=1602 or size<=0 or len(state)!=80*PHYSICAL or len(codes)!=4*PHYSICAL:
            raise ValueError('invalid second native stage')
        packed = [(level-800)*hard[s] if s<PHYSICAL else 0 for s in range(WIDTH)]
        first = PHYSICAL-level
        for s in range(first,PHYSICAL):
            bits, = unpack_from('<Q', state, 80*s+16)
            mark = -(bits//2) if bits%2 else bits//2
            if packed[s]!=mark or codes[4*s]%16!=1:
                raise ValueError(f'no-layer upper differs at {s}')
    raw = pack(f'<{WIDTH}q', *packed)
    (BRIDGE/'rebate800-phase/second-suffix.bin').write_bytes(raw)
    print(level, size, hits, 'addresses', first, PHYSICAL-1, 'SHA256', sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
