#!/usr/bin/env python3
"""Reprice wider score intervals without altering the rebate-800 sieve stages."""

import argparse
from pathlib import Path
import os
from shutil import copyfile
import subprocess
import tempfile

from check_quadratic_rebate800_ordinary_two import simplified_source
from scout_quadratic_phase_merge import profile as phase_profile, substitute
from scout_quadratic_rebate800_endpoints import ARCHIVE
from scout_quadratic_rebate800_group_merge import rebate800_header

PROFILE = (
    (29504, 29600, 48),
    (29600, 29800, 40),
    (29800, 30024, 32),
    (30024, 30480, 24),
    (30480, 30800, 16),
    (30800, 31080, 8),
    (31080, 31216, 4),
    (31216, 31276, 2),
    (31276, 31296, 1),
)
PHASES = '1600:1,2816:4,3200:4,6400:8'
REUSE_PROFILE = (
    *PROFILE[:2],
    (29800, 29992, 32),
    (29992, 30024, 16),
    (30024, 30432, 24),
    (30432, 30800, 16),
    *PROFILE[5:],
)


def fixed_intervals(profile):
    for first, last, width in profile:
        if (last - first) % width:
            raise ValueError("the row width does not divide its profile segment")
        for lo in range(first, last, width):
            yield lo, lo + width


def source_for_intervals(source, intervals):
    code = simplified_source(source)
    first = code.index('  if (allRows) {', code.index('std::vector<Row> fixedRows() {'))
    stop = code.index('  return rows;', first)
    rows = ''.join(f'  append({lo},{hi});\n' for lo, hi in intervals)
    code = code[:first] + rows + code[stop:]
    return substitute(code, '  if (archive)\n    std::cerr << "row "', '  std::cerr << "row "')


def reuse_archived_routes(code, checkpoint_step, export=False):
    start = code.index('void readStage(')
    stop = code.index('\n// Sweep future blocks', start)
    code = code[:start] + r'''
template<class T> T wordAt(std::ifstream &is) {
  T x;
  if (!is.read(reinterpret_cast<char*>(&x), sizeof(x)))
    throw std::logic_error("missing route word");
  return x;
}
void readHead(std::vector<Row> &rows) {
  std::ifstream is("affine-head-bands.bin", std::ios::binary);
  for (int k = Z; k < 8193; ++k) {
    if (wordAt<std::uint16_t>(is) != k) throw std::logic_error("head score mismatch");
    const int count = wordAt<std::uint16_t>(is);
    for (int j = 0; j < count; ++j) {
      wordAt<std::uint16_t>(is);
      wordAt<std::uint16_t>(is);
      const int address = wordAt<std::uint16_t>(is);
      const i64 hard = wordAt<i64>(is), mark = wordAt<i64>(is);
      for (auto &row : rows) {
        const int offset = address - (33537 - row.low + k);
        if (offset < 0 || address > S) continue;
        const i64 raw = std::max<i64>(0, mark + (row.high - row.low + offset) * hard);
        auto &fee = row.fee.at(k - Z);
        fee = std::min(fee, ceildiv(raw, row.y));
      }
    }
  }
}
struct Route {int left, right, offset;};
std::vector<std::vector<Route>> oldTailRoutes() {
  std::vector<std::vector<Route>> values(2337);
  std::ifstream is("common-tail-runs.bin", std::ios::binary);
  int left = 10435;
  for (int j = 0; j < 2456; ++j) {
    const int right = 10435 + wordAt<std::uint16_t>(is);
    const int stage = wordAt<std::uint16_t>(is);
    const int offset = wordAt<std::uint16_t>(is);
    values.at(stage).push_back({left,right,offset});
    left = right;
  }
  if (left != 33141) throw std::logic_error("tail routing range mismatch");
  values[0].push_back({left,33185,0});
  return values;
}
void readStage(std::vector<Row> &rows, int stage,
               const std::vector<Window> &groups, size_t first, const Vec &hard,
               const Vec &marked) {
  const int level = stage == 0 ? 0 : groups.at(first + stage - 1).factor.score;
  static const auto routes = oldTailRoutes();
  for (const Route &route : routes.at(stage)) {
    for (auto &row : rows) {
      const int origin = 33537 - row.low;
      const int left = std::max(route.left, origin + std::max(8193,level));
      const int right = std::min(route.right, origin + row.y);
      const int span = row.high - row.low + route.offset;
      for (int s = left; s < right; ++s) {
        const int address = s + route.offset;
        if (address > S) throw std::logic_error("unreadable reused address");
        const i64 raw = std::max<i64>(0, marked.at(address) + span * hard.at(address));
        auto &fee = row.fee.at(s - origin - Z);
        fee = std::min(fee, ceildiv(raw, row.y));
      }
    }
  }
}
''' + code[stop:]
    if checkpoint_step:
        code = substitute(code, 'void readStage(std::vector<Row> &rows, int stage,', r'''
Vec oldPrices(const char *filename, int count) {
  std::ifstream is(filename, std::ios::binary);
  Vec raw;
  for (int j = 0; j < count; ++j) {
    raw.push_back(wordAt<i64>(is) + 29108LL * 25000);
    wordAt<std::uint32_t>(is);
  }
  return raw;
}
void readStage(std::vector<Row> &rows, int stage,''')
        code = substitute(code, '  static const auto routes = oldTailRoutes();', f'''
  static const auto routes = oldTailRoutes();
  static const auto unit = oldPrices("old-tail-1.bin", 22703);
  static const auto wide = oldPrices("old-tail-4.bin", 22575);
  static Vec checkpoint;
  if (stage % {checkpoint_step} == 0) checkpoint = hard;''')
        code = substitute(code, '        const i64 raw = std::max<i64>(0, marked.at(address) + span * hard.at(address));',
                          r'''        const int width = row.high - row.low;
        i64 raw = 0;
        if (s >= 33141)
          raw = std::max<i64>(0, marked.at(address) + span * hard.at(address));
        else if (width == 1)
          raw = unit.at(s - 10435);
        else if (s < 10566)
          raw = unit.at(s - 10435) + (width - 1) * checkpoint.at(address);
        else if (width >= 4)
          raw = wide.at(s - 10566) + (width - 4) * checkpoint.at(address);
        else if (s >= 33138) {
          if (hard.at(address) < 0) throw std::logic_error("negative hard slope at tail seam");
          raw = wide.at(s - 10566);
        } else
          raw = ceildiv(i128(4 - width) * unit.at(s - 10435) + i128(width - 1) * wide.at(s - 10566), 3);''')
    code = substitute(code, '  readStage(rows, 0, groups, first, avoidPositive, positive[0]);',
                      '  readHead(rows);\n  readStage(rows, 0, groups, first, avoidPositive, positive[0]);')
    if export:
        code = substitute(code, 'void readHead(std::vector<Row> &rows) {', r'''
std::array<Vec,49> tailRawTapes;
void readHead(std::vector<Row> &rows) {
  std::ofstream output("head-rows.bin", std::ios::binary);
  std::vector<std::vector<std::uint16_t>> winners(rows.size(), std::vector<std::uint16_t>(8193-Z));
  for (auto &row : rows) {
    tailRawTapes.at(row.high - row.low).resize(33185-10435,-1);
  }''')
        code = substitute(code, '''        auto &fee = row.fee.at(k - Z);
        fee = std::min(fee, ceildiv(raw, row.y));''', r'''        auto &fee = row.fee.at(k - Z);
        const auto rounded = ceildiv(raw, row.y);
        if (rounded < fee) {
          fee = rounded;
          winners.at(&row - rows.data()).at(k-Z) = j;
        }''')
        code = substitute(code, '''  }
}
struct Route {int left, right, offset;};''', r'''  }
  std::ofstream picked("head-winners.bin", std::ios::binary);
  for (std::size_t i = 0; i < rows.size(); ++i) {
    output.write(reinterpret_cast<const char *>(rows[i].fee.data()),(8193-Z)*sizeof(i64));
    picked.write(reinterpret_cast<const char *>(winners[i].data()),(8193-Z)*sizeof(std::uint16_t));
  }
  if (!output || !picked) throw std::logic_error("cannot export head witnesses");
}
struct Route {int left, right, offset;};''')
        code = substitute(code, '''        auto &fee = row.fee.at(s - origin - Z);
        fee = std::min(fee, ceildiv(raw, row.y));''', r'''        i64 &shared = tailRawTapes.at(row.high - row.low).at(s-10435);
        if (shared != -1 && shared != raw) throw std::logic_error("tail witnesses differ by row");
        shared = raw;
        auto &fee = row.fee.at(s - origin - Z);
        fee = std::min(fee, ceildiv(raw, row.y));''')
        code = substitute(code, '''  bool all = true;
  for (const auto &r : rows) {''', r'''  for (std::size_t width = 0; width < tailRawTapes.size(); ++width) {
    const auto &tape = tailRawTapes[width];
    if (tape.empty()) continue;
    std::ofstream out("tail-raw-" + std::to_string(width) + ".bin", std::ios::binary);
    out.write(reinterpret_cast<const char *>(tape.data()),tape.size()*sizeof(i64));
    if (!out) throw std::logic_error("cannot export the tail roof");
  }
  bool all = true;
  for (const auto &r : rows) {''')
    return code


def check(source, hard_bank, phases, profile, output, reuse, cubic_mass=False, checkpoint_step=None,
          proof_output=None):
    intervals = list(fixed_intervals(profile))
    if (intervals[0][0] != 29504 or intervals[-1][1] != 31296
            or any(upper != following for (_, upper), (following, _) in zip(intervals, intervals[1:]))):
        raise ValueError("the intervals do not cover the rebate-800 bridge")
    with tempfile.TemporaryDirectory(prefix='oppermann-wider-rows-') as directory:
        work = Path(directory)
        native = work / 'terminal.cpp'
        code = source_for_intervals(source, intervals)
        if reuse:
            archive = ARCHIVE / 'ordinary-two'
            for name in ('affine-head-bands.bin', 'common-tail-runs.bin'):
                (work / name).symlink_to(archive / name)
            if checkpoint_step:
                for width in (1, 4):
                    (work / f'old-tail-{width}.bin').symlink_to(ARCHIVE / f'tail-{width}.bin')
            code = reuse_archived_routes(code, checkpoint_step, proof_output is not None)
        native.write_text(code)
        (work / 'terminal_sieve.hpp').write_text(rebate800_header(source, cubic_mass))
        (work / 'lean-hard.bin').symlink_to(hard_bank)
        worker = work / 'terminal'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent), native, '-o', worker],
                       check=True)
        phase_arguments = [str(word) for phase in phases for word in phase]
        result = subprocess.run([worker, '1', '7440', '128', '0', *phase_arguments],
                                cwd=work, text=True, capture_output=True)
        lines = result.stderr.splitlines()
        rows = [tuple(map(int, line.split()[1:])) for line in lines if line.startswith('row ')]
        stages = [line for line in lines if line.startswith('stages ')]
        if len(stages) != 1 or [row[:2] for row in rows] != intervals:
            raise ValueError(result.stderr)
        if output:
            output.write_text(''.join('\t'.join(map(str, row)) + '\n' for row in rows))
        if proof_output is not None:
            proof_output.mkdir(parents=True, exist_ok=True)
            for name in ('head-rows.bin', 'head-winners.bin'):
                copyfile(work / name, proof_output / name)
            for path in work.glob('tail-raw-*.bin'):
                copyfile(path, proof_output / path.name)
            (proof_output / 'rows.tsv').write_text(''.join('\t'.join(map(str, row)) + '\n' for row in rows))
        for first, last, width in profile:
            segment = [row for row in rows if first <= row[0] < last]
            print(f'[{first}, {last}] width {width}, rows {len(segment)}, '
                  f'minimum (lo, hi, gross, square, marked, net) {min(segment, key=lambda row: row[-1])}')
        if result.returncode or min(row[-1] for row in rows) <= 0:
            raise SystemExit(1)
        print(f'{len(rows)} positive rows covering [{intervals[0][0]}, {intervals[-1][1]}] in {stages[0]}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = ARCHIVE / 'ordinary-two' / 'native-inputs'
    parser.add_argument('--source', type=Path, default=inputs / 'terminal.cpp')
    parser.add_argument('--hard-bank', type=Path, default=inputs / 'lean-hard.bin')
    parser.add_argument('--phases', type=phase_profile, default=PHASES)
    parser.add_argument('--unit-start', type=int, choices=(31272, 31274, 31276), default=31276)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--proof-output', type=Path, help='export shared tail caps and head witnesses')
    parser.add_argument('--cubic-mass', action='store_true', help='use a cubic upper bound for the reciprocal mass')
    parser.add_argument('--reuse-routes', action='store_true',
                        help='reuse the original head endpoints and common tail routes')
    parser.add_argument('--checkpoint-step', type=int,
                        help='extend the archived tail caps using every nth hard checkpoint')
    arguments = parser.parse_args()
    if arguments.checkpoint_step is not None and (arguments.checkpoint_step < 1 or not arguments.reuse_routes):
        parser.error('a positive checkpoint step requires --reuse-routes')
    if arguments.proof_output is not None and not arguments.checkpoint_step:
        parser.error('proof witness output requires --reuse-routes and --checkpoint-step')
    if arguments.reuse_routes:
        if arguments.phases != phase_profile(PHASES) or arguments.unit_start != 31276 or arguments.cubic_mass:
            parser.error('archived routes require the original phases and unit-row transition')
        profile = REUSE_PROFILE
    else:
        profile = (*PROFILE[:-2], (31216, arguments.unit_start, 2), (arguments.unit_start, 31296, 1))
    check(arguments.source.resolve(), arguments.hard_bank.resolve(), arguments.phases, profile, arguments.output,
          arguments.reuse_routes, arguments.cubic_mass, arguments.checkpoint_step, arguments.proof_output)


if __name__ == '__main__':
    main()
