#!/usr/bin/env python3
"""Numerically compare merged prime-block phases using the corrected four-channel recurrence."""

import argparse
from collections import Counter
from fractions import Fraction
import gzip
import json
from math import ceil
import os
from pathlib import Path
import subprocess
from struct import iter_unpack
import sys
from tempfile import TemporaryDirectory
from time import perf_counter


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from check_terminal_quadratic import centered_compressed_cost
from check_compressed_quadratic_choices import substitute, widen_child_quotients


def profile(value):
    pairs = [tuple(map(int, part.split(':'))) for part in value.split(',')]
    if any(len(pair) != 2 for pair in pairs) or not pairs or pairs[0][0] != 1600:
        raise argparse.ArgumentTypeError('specify sorted start:width pairs beginning at 1600')
    stops = [start for start, _ in pairs[1:]] + [8192]
    if any(width <= 0 or stop <= start or (stop-start) % width for (start, width), stop in zip(pairs, stops)):
        raise argparse.ArgumentTypeError('each phase must contain a whole number of positive-width blocks')
    if not {2816, 3200} <= {start for start, _ in pairs}:
        raise argparse.ArgumentTypeError('include the fixed bank boundaries 2816 and 3200')
    return pairs


def square_allowances(rebate):
    trim = rebate // 2
    numerator = 2**44 * (
        Fraction(268 * (1664 - 2 * trim), 5793**2)
        + Fraction(1920 - 2 * trim, 5 * 8192)
    )
    # Keep the rounded allowances used by the archived 800 and 944 profiles.
    archived = {800: (20700001, 19810001), 944: (18000001, 17200001)}
    return tuple(
        max(previous, ceil(numerator / (lower - trim)) + 1)
        for lower, previous in zip((29504, 30812), archived.get(rebate, (0, 0)))
    )


def prepare(source, roots, cap, rebate=800):
    code = subprocess.run(['patch', '-s', '-F', '0', '-o', '-', str(source), str(ROOT/'terminal-compressed-head.patch')],
                          text=True, capture_output=True, check=True).stdout
    code = centered_compressed_cost(widen_child_quotients(code))
    code = substitute(code, 'constexpr int physicalHigh = 31552;', f'constexpr int physicalHigh = {cap};')
    code = substitute(code, 'constexpr std::array<int, 2> roots = {2, 3};',
                      f'constexpr std::array<int, {len(roots)}> roots = {{{",".join(map(str, roots))}}};')
    code = substitute(code, 'using Marked = std::array<Vec, channels>;', '''using Marked = std::array<Vec, channels>;
std::vector<std::pair<int,int>> schedule;
bool allRows = false, archive = false;
int lastSlack = 7440, strideSlack = 128;''')
    code = substitute(code, '#include <climits>', '#include <climits>\n#include <cstdint>')
    code = substitute(code, '  Vec fee;', '  Vec fee, raw;\n  std::vector<std::uint32_t> route;')
    code = substitute(code, 'for (int slack = 1552; slack <= 7440; slack += 128)',
                      'for (int slack = 1552; slack <= lastSlack; slack += strideSlack)')
    code = substitute(code, 'constexpr int fullSlack = 7440;', 'const int fullSlack = lastSlack;')
    code = substitute(code, '    const int b = a + (a < 2816 ? 1 : a < 3200 ? 4 : a < 6400 ? 2 : 4);', '''    int width = 1;
    for (const auto [from,step] : schedule)
      if (from <= a) width = step;
    const int b = a + width;''')
    code = substitute(code, '''  for (int low = firstScore; low < endScore; low += rowWidth) {
    const int high = low + rowWidth, y = high + D / 2;
    rows.push_back({low, high, y, Vec(y - Z, INT64_MAX)});
  }''', '''  const auto append = [&](int low, int high) {
    const int y = high + D / 2;
    rows.push_back({low, high, y, Vec(y - Z, INT64_MAX),
                    archive ? Vec(y-Z,INT64_MAX) : Vec{},
                    archive ? std::vector<std::uint32_t>(y-Z) : std::vector<std::uint32_t>{}});
  };
  if (allRows) {
    for (int low = firstScore; low < endScore; low += rowWidth) append(low,low+rowWidth);
    for (int low = endScore; low < 31296; ++low) append(low,low+1);
  } else {
    for (int low : {29504, 30808, 31164}) append(low,low+4);
    for (int low : {31168, 31295}) append(low,low+1);
  }''')
    code = substitute(code, 'int main() {', '''int main(int argc, char** argv) {
  allRows = std::stoi(argv[1]) != 0;
  lastSlack = std::stoi(argv[2]);
  strideSlack = std::stoi(argv[3]);
  archive = std::stoi(argv[4]) != 0;
  for (int i = 5; i < argc; i += 2)
    schedule.emplace_back(std::stoi(argv[i]),std::stoi(argv[i+1]));''')
    code = substitute(code, 'void readRange(Row &row, ScoreRange scores, const Vec &hard,',
                      'void readRange(Row &row, ScoreRange scores, int level, const Vec &hard,')
    code = substitute(code, '  constexpr int tailStart = 8193;',
                      '  constexpr int tailStart = 8193;\n  const int level = stage == 0 ? 0 : groups.at(first+stage-1).factor.score;')
    for piece in ('outer', '{outer.begin, inner.begin}', '{inner.end, outer.end}'):
        code = substitute(code, f'readRange(row, {piece}, hard, marked)', f'readRange(row, {piece}, level, hard, marked)')
    code = substitute(code, '      fee = std::min(fee, ceildiv(std::max<i64>(offer, 0), row.y));', '''      const i64 nonnegative = std::max<i64>(offer, 0);
      fee = std::min(fee, ceildiv(nonnegative, row.y));
      if (archive && nonnegative < row.raw[k-Z]) {
        row.raw[k-Z] = nonnegative;
        row.route[k-Z] = (std::uint32_t(level)<<10) | std::uint32_t(offset);
      }''')
    square_early, square_late = square_allowances(rebate)
    code = substitute(code, '  const i64 square = r.low < 30812 ? 18000001 : 17200001;',
                      f'  const i64 square = r.low < 30812 ? {square_early} : {square_late};')
    code = substitute(code, '  const i64 net = initial - cost - square;', '''  const i64 net = initial - cost - square;
  if (archive)
    std::cerr << "row " << r.low << ' ' << r.high << ' ' << initial << ' ' << square << ' ' << cost << ' ' << net << '\\n';''')
    code = substitute(code, '  return baseN;', '''  if (archive) {
    constexpr int beginTail = 8193;
    std::ofstream headFees("head-fees.bin",std::ios::binary);
    std::ofstream headRoutes("head-routes.bin",std::ios::binary);
    for (const auto& row : rows) {
      headFees.write(reinterpret_cast<const char*>(row.fee.data()),(beginTail-Z)*sizeof(i64));
      headRoutes.write(reinterpret_cast<const char*>(row.route.data()),(beginTail-Z)*sizeof(std::uint32_t));
    }
    if (!headFees || !headRoutes) throw std::runtime_error("cannot archive head words");
    for (int width : {4,1}) {
      const auto it = std::find_if(rows.rbegin(),rows.rend(),[&](const Row& r){return r.high-r.low==width;});
      if (it==rows.rend()) throw std::logic_error("missing tail reference row");
      std::ofstream tail("tail-"+std::to_string(width)+".bin",std::ios::binary);
      for (int k = beginTail; k < it->y; ++k) {
        tail.write(reinterpret_cast<const char*>(&it->raw[k-Z]),sizeof(i64));
        tail.write(reinterpret_cast<const char*>(&it->route[k-Z]),sizeof(std::uint32_t));
      }
      if (!tail) throw std::runtime_error("cannot archive tail words");
      for (const auto& row : rows) if (row.high-row.low==width) {
        for (int k=beginTail;k<row.y;++k) {
          const int index = k+it->low-row.low-Z;
          if (row.raw[k-Z]!=it->raw[index] || row.route[k-Z]!=it->route[index]
              || row.fee[k-Z]!=ceildiv(row.raw[k-Z],row.y))
            throw std::logic_error("inconsistent shared raw quote or route");
        }
      }
    }
  }
  return baseN;''')
    code = substitute(code, '  if (stage != int(groups.size() - first))',
                      '  std::cerr << "stages " << stage << \'\\n\';\n  if (stage != int(groups.size() - first))')
    return code


def save_archive(work, destination, rows, stderr):
    destination.mkdir(parents=True,exist_ok=True)
    grouped_heads = [[] for _ in range(6593)]
    for j,(code,) in enumerate(iter_unpack('<I',(work/'head-routes.bin').read_bytes())):
        grouped_heads[j%6593].append(code)
    head_offsets = Counter(code & 1023 for slot in grouped_heads for code in slot)
    head_common = sum(len({code>>10 for code in slot})==1 for slot in grouped_heads)
    traps = {span:list(iter_unpack('<QI',(work/f'tail-{span}.bin').read_bytes())) for span in (4,1)}
    starts = {span:33536-max(lo for lo,hi,_ in rows if hi-lo==span)+8194 for span in (4,1)}
    common = [tuple(traps[span][address-starts[span]] for span in (4,1))
              for address in range(max(starts.values()),min(starts[span]+len(traps[span]) for span in (4,1)))]
    report = dict(head_scores=6593, head_scores_same_level=head_common, head_offsets=head_offsets,
                  tail_counts={span:len(words) for span,words in traps.items()}, tail_address_starts=starts,
                  tail_offsets={span:dict(Counter(code & 1023 for _,code in words)) for span,words in traps.items()},
                  tail_common_address_count=len(common),
                  tail_common_level=sum((left[1]>>10)==(right[1]>>10) for left,right in common),
                  tail_common_level_offset=sum(left[1]==right[1] for left,right in common),
                  tail_common_affine_pairs=sum(left[1]==right[1] and 0<right[0]<=left[0] and (left[0]-right[0])%3==0
                                               for left,right in common))
    budgets = [line.removeprefix('row ') for line in stderr.splitlines() if line.startswith('row ')]
    (destination/'margins.tsv').write_text('\n'.join(budgets)+'\n')
    (destination/'route-summary.json').write_text(json.dumps(report,indent=2)+'\n')
    for name in ('head-fees.bin','head-routes.bin'):
        (destination/(name+'.gz')).write_bytes(gzip.compress((work/name).read_bytes(),mtime=0))
    for span in (4,1):
        name = f'tail-{span}.bin'
        (destination/name).write_bytes((work/name).read_bytes())
    print(json.dumps(report),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='original terminal.cpp before the compressed head patch')
    parser.add_argument('hard_bank', type=Path)
    parser.add_argument('profiles', type=profile, nargs='+')
    parser.add_argument('--full', action='store_true', help='recheck every row in the bridge and the unit seam')
    parser.add_argument('--tail-slack',type=int,default=7440,help='largest numerical tail candidate threshold')
    parser.add_argument('--slack-stride',type=int,default=128,help='stride between numerical tail candidate thresholds')
    parser.add_argument('--root', type=int, action='append', help='retain this positive integer quadratic root')
    parser.add_argument('--physical-cap', type=int, choices=(31296,31552),default=31552)
    parser.add_argument('--rebate',type=int,default=944,help='nonnegative even score rebate, with row trim half as large')
    parser.add_argument('--archive',type=Path,help='store the common route, raw tail and exact integer ledgers for one full profile')
    args = parser.parse_args()
    if args.slack_stride<=0 or args.tail_slack<7440 or (args.tail_slack-1552)%args.slack_stride:
        parser.error('the last slack must be on the selected grid and at least 7440')
    roots = args.root or [2,3]
    if min(roots)<=0 or max(roots)>64:
        parser.error('the native scout accepts quadratic roots from 1 through 64')
    if not 0<=args.rebate<=1024 or args.rebate%2:
        parser.error('the score rebate must be nonnegative, even, and at most 1024')
    if args.archive and (len(args.profiles)!=1 or not args.full):
        parser.error('archiving requires one full profile')
    with TemporaryDirectory(prefix='oppermann-phase-merge-') as directory:
        work = Path(directory)
        path = work/'terminal.cpp'
        path.write_text(prepare(args.source, roots, args.physical_cap, args.rebate))
        header = (args.source.resolve().parent/'terminal_sieve.hpp').read_text()
        (work/'terminal_sieve.hpp').write_text(substitute(header, 'constexpr int D = -944;',
                                                         f'constexpr int D = -{args.rebate};'))
        (work/'lean-hard.bin').symlink_to(args.hard_bank.resolve())
        command = [os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-I', str(args.source.resolve().parent),
                   '-fsanitize=signed-integer-overflow', '-fno-sanitize-recover=signed-integer-overflow']
        subprocess.run([*command, path, '-o', work/'terminal'], check=True)
        for schedule in args.profiles:
            start = perf_counter()
            run = subprocess.run([work/'terminal', str(int(args.full)), str(args.tail_slack), str(args.slack_stride),
                                  str(int(args.archive is not None)),
                                  *(str(x) for pair in schedule for x in pair)], cwd=work, text=True, capture_output=True)
            rows = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
            if run.returncode not in (0, 1) or not rows:
                raise RuntimeError(run.stderr)
            minimum = min(rows, key=lambda row: row[2])
            stages = run.stderr.splitlines()[0]
            print(','.join(f'{start}:{width}' for start,width in schedule), stages, f'slack {args.tail_slack}',
                  f'roots {roots}', f'cap {args.physical_cap}', f'rebate {args.rebate}',
                  f'minimum {minimum[2]} at {minimum[:2]}', f'{len(rows)} rows',
                  f'{perf_counter()-start:.2f}s', flush=True)
            print('edges', [row for row in rows if row[0] in (29504,30808,31164,31168,31295)], flush=True)
            if args.archive:
                save_archive(work,args.archive,rows,run.stderr)


if __name__ == '__main__':
    main()
