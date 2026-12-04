#!/usr/bin/env python3
"""Count runs of exact minimizing recipes in the rebate-800 replay."""

import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_quadratic_rebate800_ordinary_two import simplified_source
from scout_quadratic_phase_merge import prepare, substitute


def instrument(source, ordinary_two):
    code = simplified_source(source) if ordinary_two else prepare(source, [2, 3], 31296)
    code = substitute(code, 'using Marked = std::array<Vec, channels>;', r'''using Marked = std::array<Vec, channels>;
struct Winner {
  int first = 0;
  std::uint32_t tied = 1;

  void compare(i128 &word, i128 candidate, int recipe) {
    if (candidate < word) {
      word = candidate;
      first = recipe;
      tied = std::uint32_t(1) << recipe;
    } else if (candidate == word) {
      tied |= std::uint32_t(1) << recipe;
    }
  }
};

struct RecipeCounts {
  int last = -1, runs = 0, tieRuns = 0;
  std::uint32_t shared = 0;
  std::array<int, 17> sites{};
  std::vector<std::pair<int,int>> finished;

  void add(const Winner &winner, int address) {
    ++sites.at(winner.first);
    if (winner.first != last) ++runs;
    last = winner.first;
    const auto overlap = shared & winner.tied;
    if (overlap) {
      shared = overlap;
    } else {
      if (shared) finished.emplace_back(address,std::countr_zero(shared));
      ++tieRuns;
      shared = winner.tied;
    }
  }

  void report(int level, int channel, bool upper) const {
    std::cerr << "recipe " << level << ' ' << channel << ' ' << upper << ' ' << runs << ' ' << tieRuns;
    for (int count : sites) std::cerr << ' ' << count;
    std::cerr << '\n';
    std::cerr << "route " << level << ' ' << channel << ' ' << upper;
    for (const auto [stop,recipe] : finished) std::cerr << ' ' << stop << ' ' << recipe;
    if (shared) std::cerr << ' ' << S+1 << ' ' << std::countr_zero(shared);
    std::cerr << '\n';
  }
};''')
    code = substitute(code, '      for (int s = (m + 1) * v; s <= S; ++s) {', '''      RecipeCounts upperCounts, lowerCounts;
      for (int s = (m + 1) * v; s <= S; ++s) {''')
    code = substitute(code, '        i128 lower = signedProduct(-a, avoidPositive[s], avoidNegative[s]);', '''        i128 lower = signedProduct(-a, avoidPositive[s], avoidNegative[s]);
        Winner upperRecipe, lowerRecipe;''')
    replacements = {
        'upper = std::min(upper, partialUpper);':
            'upperRecipe.compare(upper, partialUpper, 1);',
        'upper = std::min(upper, partialUpper + i128(b - a) * addterm(oldP[s + v], block, 1));':
            'upperRecipe.compare(upper, partialUpper + i128(b - a) * addterm(oldP[s + v], block, 1), 2);',
        'upper = std::min(upper, partialUpper + price);':
            'upperRecipe.compare(upper, partialUpper + price, 3);',
        'upper = std::min(upper, candidate);':
            'upperRecipe.compare(upper, candidate, 4 + (r - 2));',
        'lower = std::min(lower, partialLower + correction);':
            'lowerRecipe.compare(lower, partialLower + correction, j + (charged ? 11 : 6));',
        'upper = std::min(upper, partialUpper + correction);':
            'upperRecipe.compare(upper, partialUpper + correction, j + (charged ? 11 : 6));',
        '''upper = std::min(upper, i128(nextPositive[m - 1][s])
                                  + signedProduct(-D, avoidPositive[s], avoidNegative[s]));''':
            '''upperRecipe.compare(upper, i128(nextPositive[m - 1][s])
                                  + signedProduct(-D, avoidPositive[s], avoidNegative[s]), 6);''',
        '''lower = std::min(lower, i128(nextNegative[m - 1][s])
                                  + signedProduct(D, avoidPositive[s], avoidNegative[s]));''':
            '''lowerRecipe.compare(lower, i128(nextNegative[m - 1][s])
                                  + signedProduct(D, avoidPositive[s], avoidNegative[s]), 6);''',
    }
    for exact, replacement in replacements.items():
        if ordinary_two and exact in (
            'upper = std::min(upper, partialUpper + i128(b - a) * addterm(oldP[s + v], block, 1));',
            'upper = std::min(upper, partialUpper + price);',
        ):
            continue
        code = substitute(code, exact, replacement)
    if ordinary_two:
        code = substitute(code, '          constexpr i128 correction = 0;', '''          constexpr i128 correction = 0;
          constexpr bool charged = false;''')
    else:
        code = substitute(code, '          if (j < block.size && a < (j + 1) * b) {', '''          const bool charged = j < block.size && a < (j + 1) * b;
          if (charged) {''')
    return substitute(code, '''        nextNegative[m][s] = word(lower);
      }
    }
    positive.swap(nextPositive);''', '''        nextNegative[m][s] = word(lower);
        upperCounts.add(upperRecipe,s);
        lowerCounts.add(lowerRecipe,s);
      }
      upperCounts.report(v,m,true);
      lowerCounts.report(v,m,false);
    }
    positive.swap(nextPositive);''')


def run(source, bank, ordinary_two):
    with tempfile.TemporaryDirectory(prefix='oppermann-rebate800-recipes-') as directory:
        work = Path(directory)
        native = work / 'terminal.cpp'
        native.write_text(instrument(source, ordinary_two))
        header = (source.parent / 'terminal_sieve.hpp').read_text()
        (work / 'terminal_sieve.hpp').write_text(substitute(header, 'constexpr int D = -944;', 'constexpr int D = -800;'))
        (work / 'lean-hard.bin').symlink_to(bank)
        worker = work / 'terminal'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent), native, '-o', worker],
                       check=True)
        result = subprocess.run([worker, '0', '7440', '128', '0', '1600', '1', '2816', '4', '3200', '4', '6400', '8'],
                                cwd=work, text=True, capture_output=True)
        if result.returncode not in (0, 1):
            raise RuntimeError(result.stderr)
    rows = [list(map(int, line.split()[1:])) for line in result.stderr.splitlines() if line.startswith('recipe ')]
    routes = [list(map(int, line.split()[1:])) for line in result.stderr.splitlines() if line.startswith('route ')]
    if len(rows) != 2336*8 or any(len(row) != 22 for row in rows):
        raise ValueError('incomplete recipe counts from the native replay')
    plans = []
    for row, route in zip(rows, routes, strict=True):
        level, channel, upper = row[:3]
        runs = list(zip(route[3::2], route[4::2], strict=True))
        stops = [(channel+1)*level, *(stop for stop, _ in runs)]
        if (route[:3] != row[:3] or len(runs) != row[4] or stops[-1] != 34048
                or any(left >= right for left, right in zip(stops, stops[1:]))
                or any(not 0 <= recipe < 17 for _, recipe in runs)):
            raise ValueError(f'invalid recipe runs at {(level, channel, upper)}')
        plans.append((level, channel, upper, runs))
    margins = [list(map(int, line.split())) for line in result.stdout.splitlines()]
    return margins, rows, plans


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path, help='terminal.cpp before the compressed head patch')
    parser.add_argument('hard_bank', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--plan', type=Path, help='write run stops and chosen recipes for the checked-state generator')
    parser.add_argument('--ordinary-two', action='store_true', help='use ordinary hard sieving and only the r=2 marked correction')
    args = parser.parse_args()
    margins, rows, plans = run(args.source.resolve(), args.hard_bank.resolve(), args.ordinary_two)
    print('five sampled margins', margins)
    phases = defaultdict(list)
    for row in rows:
        level = row[0]
        phases[sum(level > stop for stop in (2816, 3200, 6401))].append(row)
    for phase, group in sorted(phases.items()):
        sites = sum(sum(row[5:]) for row in group)
        minimum = sum(row[4] for row in group)
        print('phase', phase+1, 'addresses and signs', sites, 'first-winner runs', sum(row[3] for row in group),
              'minimum runs allowing ties', minimum, 'mean run length', round(sites/minimum, 2))
    if args.output:
        labels = ['fallback', 'zero', 'zero with charge', 'occupied', 'quadratic 2', 'quadratic 3', 'neighbor']
        labels += [f'truncation {j}' for j in range(1, 6)]
        labels += [f'truncation {j} with charge' for j in range(1, 6)]
        args.output.write_text(json.dumps(dict(
            columns=['level', 'channel', 'upper', 'first-winner runs', 'minimum tie-aware runs', *labels],
            sampled_margins=margins, columns_by_stage=rows), separators=(',', ':'))+'\n')
    if args.plan:
        args.plan.write_text(json.dumps(dict(columns=['level', 'channel', 'upper', 'runs'],
                                            run_columns=['exclusive stop', 'recipe'], plans=plans),
                                        separators=(',', ':'))+'\n')


if __name__ == '__main__':
    main()
