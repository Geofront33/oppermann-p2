#!/usr/bin/env python3
"""Archive only the native words read by the first rebate-800 proof packet."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from struct import iter_unpack, unpack_from
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / 'data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase'
STOP = 34048
ROWS = (29504, 31164, 31168, 31295)
GROUP_SIZES = (4, 5, 6)


def native_words(path, stage):
    data = (path / f'snapshot-{stage}.bin').read_bytes()
    if len(data) != 80 * STOP:
        raise ValueError(f'invalid stage {stage} length')
    return data


def read_word(data, address, column):
    return unpack_from('<q', data, 8 * (STOP * column + address))[0]


def extract(path):
    slots = [{33537 - lo + 1600 + j for lo in ROWS} for j in range(4)]
    caps = [[] for _ in range(4)]
    for span, first in ((1, 10435), (4, 10566)):
        entries = iter_unpack('<QI', (ARCHIVE / f'tail-{span}.bin').read_bytes())
        for s, (cap, route) in enumerate(entries, first):
            score, offset = divmod(route, 1024)
            if 1601 <= score <= 1603:
                j = score - 1600
                slots[j].add(s + offset)
                caps[j].append((s + offset, span + offset, cap))
    for j in range(3, 0, -1):
        score = 1600 + j
        increments = range(max(2, GROUP_SIZES[j - 1]) + 1)
        slots[j - 1].update(s + i * score for s in slots[j] for i in increments if s + i * score < STOP)

    seed = native_words(path, 0)
    for s in range(STOP):
        p, n = read_word(seed, s, 0), read_word(seed, s, 1)
        for m in range(4):
            a = 33137 - s + 800 * m
            up, down = (a * p, a * n) if 0 <= a else (-a * n, -a * p)
            if (read_word(seed, s, 2 + 2 * m), read_word(seed, s, 3 + 2 * m)) != (up, down):
                raise ValueError(f'native seed differs at address {s} channel {m}')

    words = [[]]
    for j in range(1, 4):
        data = native_words(path, j)
        score = 1600 + j
        words.append([(s, [read_word(data, s, c) if c < 2 or (c // 2) * score <= s else 0
                           for c in range(10)]) for s in sorted(slots[j])])
    return dict(slots=[sorted(s) for s in slots], words=words, caps=caps)


def capture(source, bank, output):
    from scout_quadratic_phase_merge import prepare, substitute

    dump = '''  const auto dump = [&](int stage) {
    std::ofstream tape("snapshot-"+std::to_string(stage)+".bin",std::ios::binary);
    const auto emit = [&](const Vec& column) {
      tape.write(reinterpret_cast<const char*>(column.data()),(S+1)*sizeof(i64));
    };
    emit(avoidPositive);
    emit(avoidNegative);
    for (int m=0; m<channels; ++m) {
      emit(positive[m]);
      emit(negative[m]);
    }
    if (!tape) throw std::runtime_error("incomplete initial snapshot");
  };
  dump(0);
'''
    code = prepare(source, [2, 3], 31296)
    start = '  readStage(rows, 0, groups, first, avoidPositive, positive[0]);'
    code = substitute(code, start, dump + start)
    code = substitute(code, '    ++stage;', '    ++stage;\n    dump(stage);\n    if (stage==3) std::exit(0);')
    native = output / 'terminal.cpp'
    native.write_text(code)
    header = (source.parent / 'terminal_sieve.hpp').read_text()
    (output / 'terminal_sieve.hpp').write_text(substitute(header, 'constexpr int D = -944;', 'constexpr int D = -800;'))
    (output / 'lean-hard.bin').symlink_to(bank.resolve())
    worker = output / 'terminal'
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent.resolve()),
                    native, '-o', worker], check=True)
    subprocess.run([worker, '0', '7440', '128', '0', '1600', '1', '2816', '4', '3200', '4', '6400', '8'],
                   cwd=output, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    route = parser.add_mutually_exclusive_group()
    route.add_argument('--snapshots', type=Path)
    route.add_argument('--native-source', type=Path)
    parser.add_argument('--hard-bank', type=Path)
    args = parser.parse_args()
    archive = ARCHIVE / 'initial-phase.json'
    if args.native_source:
        if not args.hard_bank:
            parser.error('--native-source requires --hard-bank')
        with TemporaryDirectory(prefix='oppermann-rebate800-initial-') as directory:
            output = Path(directory)
            capture(args.native_source, args.hard_bank, output)
            pilot = extract(output)
        archive.write_text(json.dumps(pilot, separators=(',', ':'))+'\n')
    elif args.snapshots:
        pilot = extract(args.snapshots)
        archive.write_text(json.dumps(pilot, separators=(',', ':'))+'\n')
    else:
        pilot = json.loads(archive.read_text())
    print('Closure addresses:', [len(s) for s in pilot['slots']], 'tail caps:', [len(c) for c in pilot['caps']])


if __name__ == '__main__':
    main()
