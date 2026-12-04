#!/usr/bin/env python3
"""Count backwards physical dependencies while retaining just two mutable stage masks."""

import argparse
from collections import defaultdict
from functools import reduce
import json
from math import gcd
from pathlib import Path
from struct import iter_unpack

from scout_quadratic_rebate800_endpoints import ARCHIVE, heads, native_frames, route


ADDRESS_COUNT = 34048
MASK = (1 << ADDRESS_COUNT) - 1
WIDE = ((1 << (4 * 416)) - 1) // 15
UNIT = (1 << 128) - 1
PHASES = ('exact-1', 'exact-4', 'implicit-4', 'implicit-8')


def phase_index(level):
    return sum(level > stop for stop in (2816, 3200, 6401))


def tail_addresses(archive):
    result = defaultdict(set)
    for width, start in ((1, 10435), (4, 10566)):
        entries = iter_unpack('<QI', (archive / f'tail-{width}.bin').read_bytes())
        for address, (_, encoded) in enumerate(entries, start):
            level, offset = divmod(encoded, 1024)
            result[level].add(address + offset)
    return result


def collect(source, bank, archive):
    head_levels = [level for level, in iter_unpack('<H', (archive / 'head-levels.bin').read_bytes())]
    envelopes = (archive / 'head-envelopes.bin').read_bytes()
    result = []
    for level, size, words in native_frames(source, bank, archive, head_levels, geometry=True):
        normal, restricted = set(), set()
        limits, scores = heads(level, head_levels, envelopes)
        modulus = (1, 4, 4, 8)[phase_index(level)]
        for width, requests in limits.items():
            demands = {s: [(width, cap)] for s, cap in requests.items()}
            selected = set(route(demands, words, width).values())
            normal.update(selected)
            restricted.update(selected if modulus == 1 else route(demands, words, width, modulus).values())
        result.append([level, size, scores, sorted(normal), sorted(restricted)])
    if len(result)!=2337 or result[0][0:2]!=[0,0] or any(x[0]>=y[0] for x,y in zip(result,result[1:])):
        raise ValueError('unexpected physical stage schedule')
    return result


def address_mask(addresses):
    data = bytearray(ADDRESS_COUNT // 8)
    for address in addresses:
        data[address // 8] |= 1 << (address % 8)
    return int.from_bytes(data, 'little')


def direct_heads(scores):
    result = 0
    for score in scores:
        result |= (WIDE << (2373 + score)) | (UNIT << (2242 + score))
    return result


def support_mask(current, level, size):
    result = current
    reach = min(max(2, size), (ADDRESS_COUNT-1) // level)
    for j in range(1, reach + 1):
        result |= current << (j * level)
    return result & MASK


def cost(frames, tails, variant, extent):
    updates = [0] * len(PHASES)
    anchor = [0] * len(PHASES)
    for block in range(1, len(frames), extent):
        needed = 0
        for j in range(min(block+extent, len(frames))-1, block-1, -1):
            level, size, scores, normal, restricted = frames[j]
            heads_mask = (direct_heads(scores) if variant == 'direct' else
                          address_mask(normal if variant == 'right' else restricted))
            current = needed | heads_mask | address_mask(tails[level])
            updates[phase_index(level)] += current.bit_count()
            needed = support_mask(current, level, size)
        anchor[phase_index(frames[block][0])] += needed.bit_count()
    return updates, anchor


def density(frames, tails):
    counts = [[0, 0, 0] for _ in PHASES]
    needed = 0
    for level, size, _, normal, _ in reversed(frames[1:]):
        current = needed | address_mask(normal) | address_mask(tails[level])
        first = (current & -current).bit_length() - 1
        stats = counts[phase_index(level)]
        stats[0] += current.bit_count()
        stats[1] += current.bit_length() - first if current else 0
        stats[2] += 1
        needed = support_mask(current, level, size)
    for phase, (used, hull, stages) in zip(PHASES, counts, strict=True):
        print(phase, 'dependency hull', used, hull, f'{used/hull:.4%}', f'{used/stages:.1f} addresses per stage')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=ARCHIVE)
    parser.add_argument('--native-source', type=Path)
    parser.add_argument('--hard-bank', type=Path)
    args = parser.parse_args()
    archive = args.archive
    data = archive / 'endpoint-closure-addresses.json'
    if args.native_source:
        if not args.hard_bank:
            parser.error('--native-source requires --hard-bank')
        frames = collect(args.native_source, args.hard_bank, archive)
        data.write_text(json.dumps(frames, separators=(',', ':'))+'\n')
    else:
        frames = json.loads(data.read_text())
    tails = tail_addresses(archive)
    levels = {level for level, *_ in frames}
    if not tails.keys() <= levels:
        raise ValueError('some archived tail stages have no physical frame')
    phases = {phase: [frame for frame in frames[1:] if phase_index(frame[0]) == i]
              for i, phase in enumerate(PHASES)}
    for phase, group in phases.items():
        print(phase, 'groups', len(group), 'score gcd', reduce(gcd, (frame[0] for frame in group)),
              'head endpoints', sum(len(frame[3]) for frame in group),
              'same-residue heads', sum(len(frame[4]) for frame in group))
    for extent in (1, 2, 4, 8, 16, 64, 2336):
        for variant in ('direct', 'right', 'residue'):
            updates, anchor = cost(frames, tails, variant, extent)
            print(extent, variant, 'updates', sum(updates), updates, 'anchor reads', sum(anchor), anchor)
    density(frames, tails)


if __name__ == '__main__':
    main()
