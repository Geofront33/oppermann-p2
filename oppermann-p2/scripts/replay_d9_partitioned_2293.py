#!/usr/bin/env python3
"""Replay the common refund heads and either form of the D9 marking bands."""

import argparse
import json

from replay_d9_compact_band import PROJECT, replay


ARCHIVE = PROJECT / 'data/compact-d9/compression/2293-2354-z239'
SEPARATED = PROJECT / 'data/compact-d9/compression/2293-2325-z239-separated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--memory', type=int, default=9600)
    parser.add_argument('--separated-left', action='store_true',
                        help='use the two wider left marking bands and their shared D8 head')
    parser.add_argument('--reuse-shapes', action='store_true', help='resume from compatible checked shape checkpoints')
    args = parser.parse_args()
    if args.memory <= 0:
        parser.error('Lean memory limit must be positive')

    variant = 'Separated' if args.separated_left else 'Shared'
    source = SEPARATED if args.separated_left else ARCHIVE
    ledger = 'scout.json' if args.separated_left else 'chords-six.json'
    bands = json.loads((source / ledger).read_text())
    first = bands[0]['start']
    for band in bands:
        start, stop = band['start'], band['end']
        receipts = source / 'proof-inputs' / f'{start}-{stop}'
        refund = ARCHIVE / 'proof-inputs' / f'{start}-{stop}' / 'common'
        for module in ('RefundVerified', 'AffineRefund'):
            replay(refund, module, args.memory, recover_memory=True)
        edges = band['edges']
        for left, right in zip(edges, edges[1:]):
            replay(receipts / f'{left}-{right}', 'Verified', args.memory, recover_memory=True,
                   module_name=f'AdaptiveD9{variant}Mark{left}Through{right}', reuse_shapes=args.reuse_shapes)
        result = replay(receipts / 'common', 'Verified', args.memory,
                        recover_memory=True, module_name=f'AdaptiveD9{variant}{first}Through{stop}')
        print(result)


if __name__ == '__main__':
    main()
