#!/usr/bin/env python3
"""Measure a tighter Abel increase charge on already directed wide-row prices."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
from struct import iter_unpack, unpack_from

from gen_joint_implicit_centered import centered_term, rounded_up
from gen_quadratic_checkpoint_fees import ANCHOR, DATA, HEAD, LOW_SCORE, RECEIPTS, TAIL_SCORE, PROJECT


OLD = 12001
LATE = 5120
ABSOLUTE_START = 10435
SEED_START = 33141
GUARD = 29108 * 25_000


def price_tapes():
    official = {w: [q+GUARD for q, _ in iter_unpack('<QI', (DATA / f'tail-{w}.bin').read_bytes())]
                for w in (1, 4)}
    hard = [q for q, in iter_unpack('<Q', (DATA/'ordinary-two/wide-checkpoint-hard.bin').read_bytes())]
    source = (PROJECT/'OppermannP2/HalfTerminalQuadraticRebate800WideRoutePilot.lean').read_text()
    literal = source.split('def extensionHardWords', 1)[1].split('#[', 1)[1].split(']', 1)[0]
    seed = [int(word) for word in re.findall(r'[0-9]+', literal)]
    if (len(official[1]), len(official[4]), len(hard), len(seed)) != (22703, 22575, 22706, 44):
        raise ValueError('inconsistent archived tail geometry')
    return official, hard, seed


def raw(width, address, tapes):
    official, hard, seed = tapes
    if address >= SEED_START:
        return width * seed[address-SEED_START]
    j = address-ABSOLUTE_START
    if width == 1:
        return official[1][j]
    if address < 10566:
        return official[1][j]+(width-1)*hard[j]
    wide = official[4][j-131]
    if width >= 4:
        return wide+(width-4)*hard[j]
    if address >= 33138:
        return wide
    return rounded_up((4-width)*official[1][j]+(width-1)*wide, 3)


def suffix_increases(rows):
    by_width = defaultdict(list)
    for row in rows:
        lo, hi = row['lo'], row['hi']
        by_width[hi-lo].append(ANCHOR-lo+TAIL_SCORE)
    tapes = price_tapes()
    result = {}
    for width, starts in by_width.items():
        begin, end = min(starts), ANCHOR+width-400
        variation = [0]*(end-begin)
        after, used = 0, 0
        for address in range(end-1, begin-1, -1):
            current = raw(width, address, tapes)
            used += max(0, after-current)
            variation[address-begin] = used
            after = current
        for address in starts:
            result[width, address] = variation[address-begin]
    return result


def increase_saving(current, after, denominator):
    rise = max(0, after-current)
    return rounded_up(rise, OLD)-rounded_up(rise, denominator)


def evaluate(archive, denominator):
    meta = json.loads((archive/'prices.json').read_text())
    head = (archive/'head-tapes.bin').read_bytes()
    if len(head) != 8*HEAD*len(meta['heads']):
        raise ValueError('the head tape does not match the price ledger')
    tapes = [unpack_from(f'<{HEAD}Q', head, 8*HEAD*j) for j in range(len(meta['heads']))]
    head_gain = [sum(increase_saving(words[k-LOW_SCORE], words[k+1-LOW_SCORE], denominator)
                     for k in range(LATE-1, TAIL_SCORE-1)) for words in tapes]
    variation = suffix_increases(meta['rows'])
    result = []
    for row in meta['rows']:
        lo, hi, panel = row['lo'], row['hi'], row['head']
        seam = tapes[panel][-1]
        if meta['heads'][panel]['cost']+centered_term(8192,seam,row['firstTail'])+row['tail'] != row['debit']:
            raise ValueError(f'inconsistent shared debit at {(lo,hi)}')
        rises = variation[hi-lo, ANCHOR-lo+TAIL_SCORE]
        # Subtract the floor of the rational saving to preserve an upper bound
        # after the original upward rounding of the two-panel tail estimate.
        tail_saving = rises*(denominator-OLD)//(OLD*denominator*(hi-400))
        saving = head_gain[panel] + increase_saving(seam, row['firstTail'], denominator) + tail_saving
        result.append((lo, hi, row['margin'], saving, row['margin']+saving))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, nargs='?', default=RECEIPTS)
    parser.add_argument('--denominator', type=int, choices=(32000, 44000), default=44000)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rows = evaluate(args.archive, args.denominator)
    summary = dict(rows=len(rows), denominator=args.denominator,
                   before=min(rows, key=lambda r:r[2]), after=min(rows, key=lambda r:r[-1]),
                   savings=(min(r[3] for r in rows), max(r[3] for r in rows)))
    print(json.dumps(summary))
    if args.output:
        args.output.write_text(''.join('\t'.join(map(str,r))+'\n' for r in rows))


if __name__ == '__main__':
    main()
