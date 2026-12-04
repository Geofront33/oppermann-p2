#!/usr/bin/env python3
"""Reprice a score cover from the lower hull of the eligible sieve states."""

import argparse
from fractions import Fraction
import json
from math import ceil
import os
from pathlib import Path
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory

from check_quadratic_rebate800_wide_rows import source_for_intervals
from scout_quadratic_phase_merge import profile, substitute
from scout_quadratic_rebate800_group_merge import NATIVE_INPUTS, rebate800_header
from scout_quadratic_row_path import ARCHIVED_PROFILE, CUBIC_PROFILE, ENDPOINTS, ORDINARY, intervals, shortest_cover


CPP = r'''struct OfferLine {
  i64 hard;
  i64 mark;
  int stage;
};

std::vector<std::vector<OfferLine>> offerHulls(S+1);
std::vector<OfferLine> previousOffers(S+1);
bool affineReplay = false;
bool allTailOffsets = false;
bool exportWitnesses = false;
int tailScore = 8193;
struct Rise { i64 gain = 0, oldQuote = 0, newQuote = 0; int stage = 0, level = 0, address = 0; } largestRise;

i128 evaluateLine(OfferLine line, int span) {
  return i128(line.mark) + i128(span)*line.hard;
}

struct AddressOffer {
  OfferLine line{};
  int address = -1;

  i128 at(int shiftedWidth) const {
    return address < 0 ? i128(INT64_MAX) : evaluateLine(line,address+shiftedWidth);
  }
};

std::vector<std::vector<AddressOffer>> headWitnesses;

AddressOffer lowerOffer(AddressOffer a, AddressOffer b, int shiftedWidth) {
  if (a.address < 0) return b;
  if (b.address < 0) return a;
  return a.at(shiftedWidth) <= b.at(shiftedWidth) ? a : b;
}

i64 nonnegativeOffer(AddressOffer offer, int shiftedWidth) {
  if (offer.address < 0) throw std::logic_error("no readable offer");
  return word(std::max<i128>(0,offer.at(shiftedWidth)));
}

template<class T> void writeWitnessWord(std::ostream &out, T x) {
  out.write(reinterpret_cast<const char*>(&x),sizeof(T));
}

void writeWitness(std::ostream &out, AddressOffer offer, int query) {
  if (offer.line.stage < 0 || offer.line.stage > UINT16_MAX ||
      offer.address < query || offer.address > S || offer.address-query > UINT16_MAX)
    throw std::logic_error("invalid offer witness");
  writeWitnessWord(out,std::uint16_t(offer.line.stage));
  writeWitnessWord(out,std::uint16_t(offer.address-query));
  writeWitnessWord(out,offer.line.hard);
  writeWitnessWord(out,offer.line.mark);
}

void recordOffer(int address, OfferLine next) {
  auto &hull = offerHulls.at(address);
  if (!hull.empty() && hull.back().hard < next.hard)
    throw std::logic_error("ordinary hard offer was not nonincreasing");
  if (!hull.empty() && hull.back().hard == next.hard) {
    if (hull.back().mark <= next.mark) return;
    hull.pop_back();
  }
  while (hull.size() >= 2) {
    const auto earlier = hull[hull.size()-2], middle = hull.back();
    const i128 lhs = (i128(middle.mark)-earlier.mark) * (i128(middle.hard)-next.hard);
    const i128 rhs = (i128(next.mark)-middle.mark) * (i128(earlier.hard)-middle.hard);
    if (lhs < rhs) break;
    hull.pop_back();
  }
  hull.push_back(next);
}

OfferLine hullOffer(int address, int span) {
  const auto &hull = offerHulls.at(address);
  if (hull.empty()) throw std::logic_error("no live state at address");
  size_t lo = 0, hi = hull.size()-1;
  while (lo < hi) {
    const size_t mid = (lo+hi)/2;
    if (evaluateLine(hull[mid], span) <= evaluateLine(hull[mid+1], span)) hi = mid;
    else lo = mid+1;
  }
  return hull.at(lo);
}

constexpr std::array<int, 13> offsets = {
  0, 4, 16, 32, 48, 64, 96, 128, 160, 192, 256, 384, 512};

AddressOffer affineOffer(int address, int width) {
  AddressOffer result;
  for (int offset : offsets) {
    if (address+offset > S) break;
    result = lowerOffer(result,{hullOffer(address+offset,width+offset),address+offset},width-address);
  }
  return result;
}

AddressOffer stageOffer(int address, int width, int stage, const Vec &hard, const Vec &marked) {
  AddressOffer result;
  for (int offset : offsets) {
    const int t = address+offset;
    if (t > S) break;
    result = lowerOffer(result,{{hard[t],marked[t],stage},t},width-address);
  }
  return result;
}

// Before tailScore only record states with level <= k. Above that
// score the common address hull contains every eligible prefix.
void readAffine(std::vector<Row> &rows, int stage,
                const std::vector<Window> &groups, size_t first,
                const Vec &hard, const Vec &marked) {
  const int level = stage == 0 ? 0 : groups.at(first+stage-1).factor.score;
  tailScore = std::max(8193,groups.back().factor.score);
  const int next = first+stage == groups.size() ? tailScore : groups.at(first+stage).factor.score;
  if (exportWitnesses && stage == 0) {
    headWitnesses.resize(rows.size());
    for (auto &row : headWitnesses) row.reserve(tailScore-Z);
    std::ofstream levels("stage-levels.bin",std::ios::binary);
    writeWitnessWord(levels,std::uint32_t(groups.size()-first+1));
    writeWitnessWord(levels,std::uint16_t(0));
    for (size_t j = first; j < groups.size(); ++j)
      writeWitnessWord(levels,std::uint16_t(groups[j].factor.score));
    if (!levels) throw std::logic_error("failed to record stage levels");
  }
  for (int t = level; t <= S; ++t) {
    const OfferLine update{hard.at(t),marked.at(t),stage};
    // Compare consecutive actual offers on the test row [31290,31294]
    // with zero offset, keeping only common physically eligible scores.
    const int k = t - 33537 + 31290;
    if (stage > 0 && k >= std::max(Z,level) && k < 31294 + D/2) {
      const i64 oldQuote = ceildiv(std::max<i128>(0,evaluateLine(previousOffers.at(t),4)),31294+D/2);
      const i64 newQuote = ceildiv(std::max<i128>(0,evaluateLine(update,4)),31294+D/2);
      if (newQuote-oldQuote > largestRise.gain)
        largestRise = {newQuote-oldQuote,oldQuote,newQuote,stage,level,t};
    }
    previousOffers.at(t) = update;
    recordOffer(t,update);
  }
  for (int k = std::max(Z,level); k < std::min(tailScore,next); ++k) {
    for (auto &row : rows) {
      const int address = 33537-row.low+k;
      const int width = row.high-row.low;
      // In this range the physical residual is at least the new weight
      // even at offset 512, so every stage keeps the old zero-layer offer.
      const auto offer = 2*k+512 <= row.low-D/2 ? stageOffer(address,width,stage,hard,marked)
                                               : affineOffer(address,width);
      row.fee.at(k-Z) = ceildiv(nonnegativeOffer(offer,width-address),row.y);
      if (exportWitnesses) headWitnesses.at(&row-rows.data()).push_back(offer);
    }
  }
}

// Insert only offers at readable addresses. The descending sweep preserves
// address >= query, and the argument width-query recovers width+offset.
struct SuffixOffers {
  static constexpr int leftEnd = -S, rightEnd = 160;
  std::vector<AddressOffer> nodes = std::vector<AddressOffer>(4*(rightEnd-leftEnd+1));

  void insert(AddressOffer offer, int node = 1, int left = leftEnd, int right = rightEnd) {
    auto &present = nodes[node];
    if (present.address < 0) {
      present = offer;
      return;
    }
    const int mid = left+(right-left)/2;
    const bool lowerLeft = offer.at(left) < present.at(left);
    const bool lowerMid = offer.at(mid) < present.at(mid);
    if (lowerMid) std::swap(offer,present);
    if (left == right) return;
    if (lowerLeft != lowerMid) insert(offer,2*node,left,mid);
    else if (offer.at(right) < present.at(right)) insert(offer,2*node+1,mid+1,right);
  }

  AddressOffer best(int shiftedWidth, int node = 1, int left = leftEnd, int right = rightEnd) const {
    const auto &present = nodes[node];
    if (present.address < 0 || left == right) return present;
    const int mid = left+(right-left)/2;
    const auto below = shiftedWidth <= mid ? best(shiftedWidth,2*node,left,mid)
                                          : best(shiftedWidth,2*node+1,mid+1,right);
    return lowerOffer(present,below,shiftedWidth);
  }
};

void finishAffine(std::vector<Row> &rows) {
  std::map<int,int> starts;
  for (const auto &row : rows) {
    const int width = row.high-row.low;
    const int start = 33537-row.low+tailScore;
    if (starts.contains(width)) starts.at(width) = std::min(starts.at(width),start);
    else starts.emplace(width,start);
  }
  std::map<int,std::vector<AddressOffer>> tails;
  for (const auto &[width,start] : starts) {
    const int stop = 33537+width+D/2;
    tails.emplace(width,std::vector<AddressOffer>(stop-start));
  }
  if (allTailOffsets) {
    SuffixOffers suffix;
    const int first = std::min_element(starts.begin(),starts.end(),[](const auto &a, const auto &b) {
      return a.second < b.second;
    })->second;
    for (int t = S; t >= first; --t) {
      for (const auto &line : offerHulls.at(t)) suffix.insert({line,t});
      for (const auto &[width,start] : starts) {
        const int stop = 33537+width+D/2;
        if (t < start || t >= stop) continue;
        const auto best = suffix.best(width-t);
        if (t == start || t == start+(stop-start)/2 || t+1 == stop) {
          i128 scan = INT64_MAX;
          for (int address = t; address <= S; ++address)
            scan = std::min(scan,evaluateLine(hullOffer(address,width+address-t),width+address-t));
          if (nonnegativeOffer(best,width-t) != std::max<i128>(0,scan))
            throw std::logic_error("tail hull differs from exhaustive address scan");
        }
        tails.at(width).at(t-start) = best;
      }
    }
  } else {
    for (const auto &[width,start] : starts) {
      auto &tape = tails.at(width);
      for (size_t i = 0; i < tape.size(); ++i) tape[i] = affineOffer(start+i,width);
    }
  }
  for (auto &row : rows) {
    const int width = row.high-row.low, start = starts.at(width);
    const auto &tape = tails.at(width);
    for (int k = tailScore; k < row.y; ++k) {
      const int address = 33537-row.low+k;
      row.fee.at(k-Z) = ceildiv(nonnegativeOffer(tape.at(address-start),width-address),row.y);
    }
  }
  if (exportWitnesses) {
    std::ofstream head("head-witnesses.bin",std::ios::binary);
    writeWitnessWord(head,std::uint32_t(rows.size()));
    writeWitnessWord(head,std::uint16_t(Z));
    writeWitnessWord(head,std::uint16_t(tailScore));
    for (const auto &row : rows) {
      writeWitnessWord(head,std::uint16_t(row.low));
      writeWitnessWord(head,std::uint16_t(row.high));
      const auto &witnesses = headWitnesses.at(&row-rows.data());
      if (witnesses.size() != size_t(tailScore-Z)) throw std::logic_error("incomplete head witnesses");
      for (int k = Z; k < tailScore; ++k) writeWitness(head,witnesses[k-Z],33537-row.low+k);
    }
    std::ofstream tail("tail-witnesses.bin",std::ios::binary);
    writeWitnessWord(tail,std::uint32_t(tails.size()));
    for (const auto &[width,witnesses] : tails) {
      const int start = starts.at(width);
      writeWitnessWord(tail,std::uint16_t(width));
      writeWitnessWord(tail,std::uint16_t(start));
      writeWitnessWord(tail,std::uint16_t(start+witnesses.size()));
      for (size_t j = 0; j < witnesses.size(); ++j) writeWitness(tail,witnesses[j],start+j);
    }
    if (!head || !tail) throw std::logic_error("failed to record offer witnesses");
  }
  std::cerr << "rise " << largestRise.gain << ' ' << largestRise.oldQuote << ' ' << largestRise.newQuote
            << ' ' << largestRise.stage << ' ' << largestRise.level << ' ' << largestRise.address << '\n';
}
'''


def score_windows(code, late_cut):
    if late_cut != 8192:
        code = substitute(code, 'for (int a = 256; a < 8192;)', f'for (int a = 256; a < {late_cut};)')
    return substitute(code, 'groups.push_back({std::move(factor), a > 3200 ? a - 1 : a, implicit});',
                      'groups.push_back({std::move(factor), a > 3200 ? a - (a+11999)/12000 : a, implicit});')


def worker_code(source, trim, denominator, late_cut, rough_score=1600, square_mass=None):
    code = score_windows(source_for_intervals(source, [(29504, 29505)]),late_cut)
    code = substitute(code, '  append(29504,29505);', '''  std::ifstream rowInput("rows.in");
  int lo = 0, hi = 0;
  while (rowInput >> lo >> hi) append(lo,hi);
  if (rows.empty() || !rowInput.eof()) throw std::logic_error("invalid input row file");''')
    code = substitute(code, '#include <climits>', '#include <climits>\n#include <map>')
    code = substitute(code, 'void readStage(std::vector<Row> &rows, int stage,', CPP + '''
void readStage(std::vector<Row> &rows, int stage,''')
    code = substitute(code, '  const int fullSlack = lastSlack;', '''  if (affineReplay) {
    readAffine(rows,stage,groups,first,hard,marked);
    return;
  }
  const int fullSlack = lastSlack;''')
    if rough_score != 1600:
        code = substitute(code, '  const Vec baseP = avoidPositive, baseN = avoidNegative;', '''  for (size_t i = 0; i < groupIndex; ++i) {
    const auto &window = groups[i];
    if (window.factor.score <= 1600) continue;
    if (window.implicit || window.factor.score != window.minimumScore + 1)
      throw std::logic_error("rough cutoff must use individual prime score buckets");
    applyOccupied(window, avoidPositive, avoidNegative);
  }
  const Vec baseP = avoidPositive, baseN = avoidNegative;''')
    code = substitute(code, '  if (stage != int(groups.size() - first))', '''  if (affineReplay) finishAffine(rows);
  if (stage != int(groups.size() - first))''')
    code = substitute(code, '  allRows = std::stoi(argv[1]) != 0;', '''  const int mode = std::stoi(argv[1]);
  affineReplay = mode != 0;
  allTailOffsets = (mode & 2) != 0;
  exportWitnesses = (mode & 4) != 0;
  allRows = true;''')
    # The square allowance follows the proven bound for the general trim.
    # Keep the original rounded round numbers for 400 to compare like with like.
    mass = Fraction(268*(1664-2*trim),5793**2) + Fraction(1920-2*trim,5*8192)
    early, late = [ceil(2**44*mass/(floor-trim))+1 for floor in (29504,30812)]
    if trim == 400:
        early, late = 20_700_001, 19_810_001
    if square_mass is None:
        square_code = f'  const i64 square = r.low < 30812 ? {early} : {late};'
    else:
        square_code = ('  const i64 square = word(((i128(1) << 44) * '
                       f'{square_mass.numerator} + i128({square_mass.denominator}) * r.y - 1) / '
                       f'(i128({square_mass.denominator}) * r.y)) + 1;')
    code = substitute(code, '  const i64 square = r.low < 30812 ? 20700001 : 19810001;', square_code)
    code = substitute(code, 'ceildiv(nextFee - fee, 12001);',
                      f'ceildiv(nextFee - fee, k + 1 < 5120 ? 12001 : {denominator});')
    return code


def reprice(rows, schedule, trim, cubic, denominator, sampling_only, late_cut, rough_score=1600,
            all_tail_offsets=False, square_mass=None, witnesses=None):
    with TemporaryDirectory(prefix='oppermann-affine-paths-') as directory:
        work = Path(directory)
        source = NATIVE_INPUTS/'terminal.cpp'
        worker = work/'terminal'
        native = work/'terminal.cpp'
        native.write_text(worker_code(source,trim,denominator,late_cut,rough_score,square_mass))
        header = substitute(rebate800_header(source,cubic),'constexpr int D = -800;', f'constexpr int D = {-2*trim};')
        header = substitute(header,'constexpr int Z = 1600;', f'constexpr int Z = {rough_score};')
        (work/'terminal_sieve.hpp').write_text(header)
        (work/'rows.in').write_text(''.join(f'{lo} {hi}\n' for lo,hi in rows))
        (work/'lean-hard.bin').symlink_to(NATIVE_INPUTS/'lean-hard.bin')
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++20', '-O3', '-fsanitize=signed-integer-overflow',
                        '-fno-sanitize-recover=signed-integer-overflow', '-I', str(source.parent),native,'-o',worker],
                       check=True)
        schedule_words = [str(value) for pair in schedule for value in pair]
        mode = 2 if all_tail_offsets else int(not sampling_only)
        if witnesses is not None:
            mode |= 4
        result = subprocess.run([worker,str(mode),'7440','128','0',*schedule_words],
                                cwd=work,capture_output=True,text=True)
        diagnostics = result.stderr.splitlines()
        ledger = [tuple(map(int,line[4:].split())) for line in diagnostics if line.startswith('row ')]
        if result.returncode not in (0,1) or [r[:2] for r in ledger] != rows:
            raise RuntimeError(result.stderr[-4000:])
        count, = [int(line.split()[1]) for line in diagnostics if line.startswith('stages ')]
        if any(row[2]-sum(row[3:5])!=row[5] for row in ledger):
            raise ValueError('inconsistent directed margin')
        rise = next((tuple(map(int,line.split()[1:])) for line in diagnostics if line.startswith('rise ')),None)
        if witnesses is not None:
            witnesses.mkdir(parents=True,exist_ok=True)
            for name in ('stage-levels.bin','head-witnesses.bin','tail-witnesses.bin'):
                copyfile(work/name,witnesses/name)
        return count, ledger, rise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--basis', type=Path, default=ORDINARY/'row-path-scout/cover146-1952.tsv')
    parser.add_argument('--intervals', type=Path, help='optional candidate interval ledger in place of the basis rows')
    parser.add_argument('--trim', type=int, nargs='+', default=[400])
    parser.add_argument('--rough-score', type=int, default=1600)
    parser.add_argument('--square-mass', type=Fraction, help='replace usual prime-square allowance coefficient')
    parser.add_argument('--reserve', type=int, default=1)
    parser.add_argument('--phases', type=profile)
    parser.add_argument('--ordinary-groups', action='store_true')
    parser.add_argument('--denominator', type=int, default=44000, choices=(12001,32000,44000))
    parser.add_argument('--through', type=int, default=8192, help='extend the final implicit-score cut')
    parser.add_argument('--late-width', type=int, default=32)
    parser.add_argument('--late-change', nargs=2, type=int, metavar=('SCORE','WIDTH'), action='append', default=[])
    parser.add_argument('--sampling-only', action='store_true')
    parser.add_argument('--all-tail-offsets', action='store_true', help='search every readable tail address')
    parser.add_argument('--witnesses', type=Path, help='export affine source words for one fixed cover')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if any(not 1 <= t <= 512 for t in args.trim) or args.reserve < 1:
        parser.error('use a positive trim at most 512 and a positive reserve')
    if not 1600 <= args.rough_score <= 2816 or (args.sampling_only and args.rough_score != 1600):
        parser.error('the affine cut must be in the individual prime score buckets')
    if args.square_mass is not None and (args.square_mass <= 0 or
                                         max(args.square_mass.as_integer_ratio()) >= 2**63):
        parser.error('the square allowance coefficient must be positive and fit in signed words')
    if args.sampling_only and args.all_tail_offsets:
        parser.error('all tail offsets require affine replay')
    if args.witnesses is not None and (args.sampling_only or args.intervals is not None or len(args.trim) != 1):
        parser.error('witness export requires one fixed affine cover and trim')
    late_schedule = [(8192,args.late_width), *map(tuple,args.late_change)]
    cuts = [start for start,_ in late_schedule[1:]]+[args.through]
    if (args.through < 8192 or (args.through == 8192 and args.late_change)
            or any(width < 1 or stop < start or (stop-start)%width
                   for (start,width),stop in zip(late_schedule,cuts,strict=True))
            or 2*(args.through+(args.through+11999)//12000) > 29504+min(args.trim)):
        parser.error('choose complete late blocks with physical score at most (29504+trim)/2')
    if args.sampling_only and args.through > 8192:
        parser.error('the sampled-prefix baseline uses the old terminal cut')
    if args.intervals is not None:
        boxes = sorted(set(tuple(map(int, line.split()[:2])) for line in args.intervals.read_text().splitlines() if line))
        if not boxes or any(not ENDPOINTS[0] <= lo < hi <= ENDPOINTS[1] or hi-lo > 160 for lo,hi in boxes):
            parser.error('invalid candidate endpoints or width')
    else:
        boxes = intervals(args.basis)
    schedule = args.phases or profile(ARCHIVED_PROFILE if args.ordinary_groups else CUBIC_PROFILE)
    early_score, early_width = next(((a,w) for a,w in schedule if a >= 1600),(2816,1))
    if args.rough_score > 1600 and (early_score > 1600 or early_width != 1 or
                                   any(a < args.rough_score and w != 1 for a,w in schedule)):
        parser.error('a new rough cutoff requires individual buckets through that score')
    if args.through > 8192:
        schedule = [*schedule,*late_schedule]
    if args.output:
        args.output.mkdir(parents=True,exist_ok=True)
    for trim in args.trim:
        stages, ledger, rise = reprice(boxes,schedule,trim,not args.ordinary_groups,args.denominator,
                                       args.sampling_only,args.through,args.rough_score,
                                       args.all_tail_offsets,args.square_mass,args.witnesses)
        cover = shortest_cover(ledger,args.reserve)
        data = dict(trim=trim, rough_score=args.rough_score, stages=stages, candidates=len(ledger), rows=len(cover),
                    weakest=min(ledger,key=lambda r:r[-1]),
                    weakest_selected=min(cover,key=lambda r:r[-1]) if cover else None, rise=rise)
        print(json.dumps(data),flush=True)
        if args.output:
            for tag, rows in (('ledger',ledger),('cover',cover)):
                (args.output/f'trim{trim}-{tag}.tsv').write_text(''.join('\t'.join(map(str,row))+'\n' for row in rows))


if __name__ == '__main__':
    main()
