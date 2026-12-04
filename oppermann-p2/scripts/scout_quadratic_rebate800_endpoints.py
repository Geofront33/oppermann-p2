#!/usr/bin/env python3
"""Cover actual rebate-800 fee requests by guarded quotes at right endpoints."""

from bisect import bisect_right
from collections import defaultdict
import argparse
import json
import os
from pathlib import Path
from struct import iter_unpack, unpack, unpack_from
import subprocess
from tempfile import TemporaryDirectory


ARCHIVE = (Path(__file__).resolve().parents[1]
           / 'data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase')
PANELS = (151, 250, 315, 358, 385, 402, 412, 427, 481, 512, 530, 541, 544)
GUARD = 667
MAX_OFFSET = 512


def heads(level, head_levels, envelopes):
    caps = {1: {}, 4: {}}
    scores = [1600 + j for j, value in enumerate(head_levels) if value == level]
    for score in scores:
        for r in range(544):
            width = 4 if r < 416 else 1
            lo = 29504 + 4 * r if r < 416 else 31168 + r - 416
            address = 33537 - lo + score
            trim = lo + width - 400
            index = 6593 * bisect_right(PANELS, r) + score - 1600
            envelope = unpack_from('<Q', envelopes, 8 * index)[0]
            limit = trim * (envelope + GUARD)
            caps[width][address] = min(limit, caps[width].get(address, limit))
    return caps, scores


def tails(archive, level, guard):
    demands = {1: defaultdict(list), 4: defaultdict(list)}
    for width, start, min_trim in [(1, 10435, 30769), (4, 10566, 29108)]:
        entries = iter_unpack('<QI', (archive / f'tail-{width}.bin').read_bytes())
        for address, (cap, code) in enumerate(entries, start):
            stage, offset = divmod(code, 1024)
            if stage == level:
                demands[width][address + offset].append((width + offset, cap + guard * min_trim))
    return demands


def route(demands, words, width, modulus=1):
    if modulus > 1:
        groups = defaultdict(dict)
        for address, caps in demands.items():
            groups[address % modulus][address] = caps
        return {address: endpoint for group in groups.values()
                for address, endpoint in route(group, words, width).items()}
    ordered = sorted(demands)
    result = {}

    def covers(first, last):
        endpoint = ordered[last]
        hard, mark = words[endpoint]
        return all(
            span - width + endpoint - addr <= MAX_OFFSET and mark + (span + endpoint - addr) * hard <= cap
            for addr in ordered[first:last + 1] for span, cap in demands[addr])

    first = 0
    while first < len(ordered):
        if not covers(first, first):
            raise ValueError(f'original request fails its cap at {ordered[first]}')
        last = first
        while last + 1 < len(ordered) and covers(first, last + 1):
            last += 1
        for addr in ordered[first:last + 1]:
            result[addr] = ordered[last]
        first = last + 1
    return result


def packed_table(routes, words):
    addresses = sorted(routes[1].keys() | routes[4].keys())
    endpoints = sorted(set(routes[1].values()) | set(routes[4].values()))
    indices = {address: index for index, address in enumerate(endpoints)}
    table = [[indices[r[addr]] if addr in r else len(endpoints)
              for addr in range(addresses[0], addresses[-1] + 1)] for r in (routes[4], routes[1])]
    return [addresses[0], *table, [[s, *words[s]] for s in endpoints]]


def native_frames(source, bank, archive, head_levels, geometry=False, ordinary_two=False):
    from scout_quadratic_phase_merge import prepare, substitute

    emit = '''  std::ifstream requested("head-levels.bin",std::ios::binary);
  std::vector<std::uint16_t> levels(6593);
  requested.read(reinterpret_cast<char*>(levels.data()),levels.size()*sizeof(std::uint16_t));
  if (!requested || !std::is_sorted(levels.begin(),levels.end()))
    throw std::runtime_error("invalid common head stages");
  const auto emitHeads = [&](int level, int groupSize) {
    const auto [first,last] = std::equal_range(levels.begin(),levels.end(),level);
    if (first==last) {
      if (GEOMETRY) {
        const std::uint32_t header[] = {std::uint32_t(level),std::uint32_t(groupSize),0,0};
        std::cout.write(reinterpret_cast<const char*>(header),sizeof(header));
        std::cout.flush();
      }
      return;
    }
    const std::uint32_t left = 33537-31295+1600+std::distance(levels.begin(),first);
    const std::uint32_t right = 33537-29504+1599+std::distance(levels.begin(),last);
    const std::uint32_t header[] = {std::uint32_t(level),std::uint32_t(groupSize),left,right-left+1};
    std::cout.write(reinterpret_cast<const char*>(header),sizeof(header));
    std::cout.write(reinterpret_cast<const char*>(avoidPositive.data()+left),header[3]*sizeof(i64));
    std::cout.write(reinterpret_cast<const char*>(positive[0].data()+left),header[3]*sizeof(i64));
    std::cout.flush();
  };
  emitHeads(0,0);
'''
    emit = emit.replace('GEOMETRY', str(geometry).lower())
    if ordinary_two:
        from check_quadratic_rebate800_ordinary_two import simplified_source
        code = simplified_source(source)
    else:
        code = prepare(source, [2, 3], 31296)
    first_read = '  readStage(rows, 0, groups, first, avoidPositive, positive[0]);'
    code = substitute(code, first_read, emit + first_read)
    code = substitute(code, '    ++stage;', '    ++stage;\n    emitHeads(v,block.size);')
    with TemporaryDirectory(prefix='oppermann-rebate800-endpoints-') as directory:
        work = Path(directory)
        native = work / 'terminal.cpp'
        native.write_text(code)
        header = (source.parent / 'terminal_sieve.hpp').read_text()
        (work / 'terminal_sieve.hpp').write_text(substitute(header, 'constexpr int D = -944;', 'constexpr int D = -800;'))
        (work / 'lean-hard.bin').symlink_to(bank.resolve())
        (work / 'head-levels.bin').symlink_to((archive / 'head-levels.bin').resolve())
        worker = work / 'terminal'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent.resolve()),
                        native, '-o', worker], check=True)
        with subprocess.Popen([worker, '0', '7440', '128', '0', '1600', '1', '2816', '4', '3200', '4', '6400', '8'],
                              cwd=work, stdout=subprocess.PIPE) as process:
            stages = set(head_levels)
            expected_levels = [None]*2337 if geometry else sorted(stages)
            for expected in expected_levels:
                header = process.stdout.read(16)
                if len(header) != 16:
                    raise RuntimeError(f'no native head frame for level {expected}')
                level, group_size, first, size = unpack('<IIII', header)
                if (expected is not None and level != expected) or (level in stages) != (0 < size) or first+size>34048:
                    raise RuntimeError(f'invalid native frame at level {expected}')
                hard = process.stdout.read(8*size)
                marks = process.stdout.read(8*size)
                if len(hard) != 8*size or len(marks) != 8*size:
                    raise RuntimeError('truncated native frame')
                words = {first+j: (p, m) for j, ((p,), (m,)) in enumerate(
                    zip(iter_unpack('<q', hard), iter_unpack('<q', marks), strict=True))}
                yield (level, group_size, words) if geometry else (level, words)
            process.stdout.read()
            if process.wait() not in (0, 1):
                raise RuntimeError('native recurrence failed')


def full_profile(source, bank, archive, head_levels, envelopes):
    rows = []
    for level, words in native_frames(source, bank, archive, head_levels):
        limits, scores = heads(level, head_levels, envelopes)
        proposals = {w: route({s: [(w, cap)] for s, cap in limits[w].items()}, words, w) for w in (1, 4)}
        before = set(proposals[1]) | set(proposals[4])
        after = set(proposals[1].values()) | set(proposals[4].values())
        offset = max(t-s for selected in proposals.values() for s,t in selected.items())
        rows.append([level, scores[0], scores[-1], 544*len(scores), len(before), len(after), offset])
    print('Head stages', len(rows), 'scores', sum(last-first+1 for _, first, last, *_ in rows),
          'requests', sum(row[3] for row in rows), 'distinct addresses', sum(row[4] for row in rows),
          'right endpoints', sum(row[5] for row in rows), 'largest offset', max(row[6] for row in rows))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, default=ARCHIVE)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--native-source', type=Path)
    parser.add_argument('--hard-bank', type=Path)
    args = parser.parse_args()
    archive = args.archive
    head_levels = [value for value, in iter_unpack('<H', (archive / 'head-levels.bin').read_bytes())]
    envelopes = (archive / 'head-envelopes.bin').read_bytes()
    if args.native_source:
        if not args.hard_bank:
            parser.error('--native-source requires --hard-bank')
        summary = full_profile(args.native_source, args.hard_bank, archive, head_levels, envelopes)
        if args.write:
            report = {'columns': ['level', 'firstScore', 'lastScore', 'requests', 'addresses', 'endpoints', 'maxOffset'],
                      'stages': summary}
            (archive / 'endpoint-head-profile.json').write_text(json.dumps(report, separators=(',', ':'))+'\n')
        return
    output = []
    for stage in range(2209, 2213):
        level = 6401 + 8 * (stage - 2112)
        data = (archive / f'2112-phase-reads/stage-{stage}-words.bin').read_bytes()
        words = {s: (hard, mark) for s, hard, mark, _ in iter_unpack('<Hqqq', data)}
        limits, scores = heads(level, head_levels, envelopes)
        routes = {width: route({s: [(width, cap)] for s, cap in limits[width].items()}, words, width)
                  for width in (1, 4)}
        packed = packed_table(routes, words)
        output.append(packed)
        print(stage, scores[0], scores[-1], 'head', [(w, len(routes[w]), len(set(routes[w].values())),
                                                     max(t - s for s, t in routes[w].items())) for w in (1, 4)],
              'distinct endpoints', len(packed[3]))
        for guard in (0, GUARD):
            tail = tails(archive, level, guard)
            tail_routes = {w: route(tail[w], words, w) for w in (1, 4)}
            print('  tail guard', guard, [(w, len(tail_routes[w]), len(set(tail_routes[w].values()))) for w in (1, 4)])
    if args.write:
        (archive / 'endpoint-head-pilot.json').write_text(json.dumps(output, separators=(',', ':'))+'\n')


if __name__ == '__main__':
    main()
