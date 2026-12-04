#!/usr/bin/env python3
"""Record one selected offer for each live channel in a compressed quadratic checkpoint."""

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import os
import shutil
from struct import iter_unpack
import subprocess
from tempfile import TemporaryDirectory


ADDRESS_COUNT = 34048
STATE_BYTES = 80
CHOICE_BYTES = 4


def substitute(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"native recurrence does not have exactly one copy of {before!r}")
    return text.replace(before, after, 1)


def simplified_recurrence(text):
    text = substitute(text, "    applyOccupied(window, avoidPositive, avoidNegative);",
                      "    apply_group(block, avoidPositive, avoidNegative);")
    return substitute(text, """        if (m < last && a <= residual && residual <= a - D) {
          const i64 between = ceildiv(i128(a - D - residual) * table[m][s]
                                        + i128(residual - a) * table[m + 1][s], -D);
          value = std::min(value, between);
        }
""", "")


def widen_child_quotients(text):
    text = substitute(text, 'namespace {\ni64 word(i128 value) {', '''namespace {
// A high residual's ratio may exceed int64 before the competing bounds are compared.
i128 ceilWide(i128 numerator, i128 positiveDenominator) {
  if (positiveDenominator <= 0) throw std::logic_error("nonpositive residual denominator");
  return numerator / positiveDenominator + (numerator % positiveDenominator > 0);
}

i64 word(i128 value) {''')
    text = substitute(text, 'ceildiv(i128(target) * positive.back()[s], a)',
                      'ceilWide(i128(target) * positive.back()[s], a)')
    interval = 'ceildiv(i128(previousWeight - target) * positive.back()[s]'
    if interval in text:
        text = substitute(text, interval, 'ceilWide(i128(previousWeight - target) * positive.back()[s]')
    return text


def instrument(text, target, last=None):
    condition = f'stage == {target}' if last is None else f'{target} <= stage && stage <= {last}'
    stem = '""' if last is None else 'std::to_string(stage) + "-"'
    finish = 'std::exit(0);' if last is None else f'if (stage == {last}) std::exit(0);'
    capture = f"""    ++stage;
    if ({condition}) {{
      const std::string stem = {stem};
      std::ofstream output(stem + "checkpoint.bin",std::ios::binary);
      std::ofstream picks(stem + "offer-choices.bin",std::ios::binary);
      std::ofstream parameters(stem + "group.txt");
      const auto signedWord = [&output](i64 value) {{
        const auto bits = static_cast<unsigned long long>(2*(value<0 ? -i128(value) : i128(value))+(value<0));
        for (int byte=0;byte<8;++byte) output.put(static_cast<char>((bits>>(8*byte))&255));
      }};
      for (int s=0;s<=S;++s) {{
        signedWord(avoidPositive[s]);
        signedWord(avoidNegative[s]);
        for (int m=0;m<4;++m) {{
          signedWord(m<channels ? positive[m][s] : 0);
          signedWord(m<channels ? negative[m][s] : 0);
        }}
        for (int byte=0;byte<4;++byte) picks.put(static_cast<char>((offerChoices[s]>>(8*byte))&255));
      }}
      output.close();
      picks.close();
      parameters << v << ' ' << block.size << ' ' << occupancy << '\\n';
      for (int j=0;j<=std::min(block.size,S/v);++j)
        parameters << block.lo.at(j) << ' ' << block.hi.at(j) << '\\n';
      parameters.close();
      if (!output || !picks || !parameters) throw std::runtime_error("could not write checkpoint and offers");
      std::cout << "stage " << stage << " score " << v << " size " << block.size << '\\n';
      {finish}
    }}"""
    edits = (
        ('#include <climits>', '#include <climits>\n#include <cstdint>'),
        ('  auto nextPositive = positive;', '''  std::vector<std::uint32_t> offerChoices(S+1, UINT32_MAX);
  const auto improve = [](i128 &current, int &selected, i128 proposed, int code) {
    if (proposed < current) {
      current = proposed;
      selected = code;
    }
  };
  auto nextPositive = positive;'''),
        ('        const int degree = std::min({block.size, (S - s) / v, 5});',
         '        int upperChoice = 1, lowerChoice = 1;\n'
         '        const int degree = std::min({block.size, (S - s) / v, 5});'),
        ('          upper = std::min(upper, partialUpper);',
         '          improve(upper, upperChoice, partialUpper, 2);'),
        ('          upper = std::min(upper, partialUpper + i128(b - a) * addterm(oldP[s + v], block, 1));',
         '          improve(upper, upperChoice, partialUpper + i128(b - a) * addterm(oldP[s + v], block, 1), 2);'),
        ('          upper = std::min(upper, partialUpper + price);',
         '          improve(upper, upperChoice, partialUpper + price, 8);'),
        ('            upper = std::min(upper, candidate);',
         '            improve(upper, upperChoice, candidate, 7+r);'),
        ('            lower = std::min(lower, partialLower + correction);',
         '            improve(lower, lowerChoice, partialLower + correction, 2+j);'),
        ('            upper = std::min(upper, partialUpper + correction);',
         '            improve(upper, upperChoice, partialUpper + correction, 2+j);'),
        ('''          upper = std::min(upper, i128(nextPositive[m - 1][s])
                                  + signedProduct(-D, avoidPositive[s], avoidNegative[s]));
          lower = std::min(lower, i128(nextNegative[m - 1][s])
                                  + signedProduct(D, avoidPositive[s], avoidNegative[s]));''',
         '''          improve(upper, upperChoice, i128(nextPositive[m - 1][s])
                                  + signedProduct(-D, avoidPositive[s], avoidNegative[s]), 0);
          improve(lower, lowerChoice, i128(nextNegative[m - 1][s])
                                  + signedProduct(D, avoidPositive[s], avoidNegative[s]), 0);'''),
        ('        nextPositive[m][s] = word(upper);', '''        const auto mask = std::uint32_t(255) << (8*m);
        const auto codes = std::uint32_t(upperChoice+16*lowerChoice) << (8*m);
        offerChoices[s] = (offerChoices[s] & ~mask) | codes;
        nextPositive[m][s] = word(upper);'''),
        ('    ++stage;', capture),
    )
    for before, after in edits:
        text = substitute(text, before, after)
    return text


def export(output, source, bank, stage, expected, simplified, last=None):
    output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="oppermann-compressed-choices-") as tmp:
        work = Path(tmp)
        updated = work / "terminal.cpp"
        original = source.read_text()
        if simplified:
            original = simplified_recurrence(original)
        if 'i128 ceilWide(' not in original:
            original = widen_child_quotients(original)
        updated.write_text(instrument(original, stage, last))
        executable = work / "terminal"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-I", source.parent,
                        "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=signed-integer-overflow",
                        updated, "-o", executable], check=True)
        (work / "lean-hard.bin").symlink_to(bank.resolve())
        report = subprocess.check_output([executable], cwd=work, text=True)
        stages = range(stage,last+1) if last is not None else (stage,)
        records = report.strip().splitlines()
        if len(records) != len(stages):
            raise ValueError("wrong number of exported checkpoints")
        for index,record in zip(stages,records,strict=True):
            prefix = '' if last is None else f'{index}-'
            checkpoint = work / (prefix + "checkpoint.bin")
            choices = work / (prefix + "offer-choices.bin")
            if checkpoint.stat().st_size != STATE_BYTES*ADDRESS_COUNT or choices.stat().st_size != CHOICE_BYTES*ADDRESS_COUNT:
                raise ValueError("incomplete compressed checkpoint")
            raw = checkpoint.read_bytes()
            if expected is not None and raw != expected.read_bytes():
                raise ValueError("instrumentation changed the native checkpoint")
            print(record, f"checkpoint SHA-256 {sha256(raw).hexdigest()}", sep="\n")
            destination = output if last is None else output / str(index)
            destination.mkdir(parents=True,exist_ok=True)
            for name in ('checkpoint.bin','offer-choices.bin','group.txt'):
                shutil.move(work / (prefix+name),destination/name)


def write_window(output, addresses, basename):
    if not addresses or addresses[0] < 0 or addresses[-1] >= ADDRESS_COUNT:
        raise ValueError("the window lies outside the physical table")
    state = (output / "checkpoint.bin").read_bytes()
    choices = (output / "offer-choices.bin").read_bytes()
    state = b"".join(state[STATE_BYTES*i:STATE_BYTES*(i+1)] for i in addresses)
    choices = b"".join(choices[CHOICE_BYTES*i:CHOICE_BYTES*(i+1)] for i in addresses)
    state_file = output / f"{basename}-state.bin"
    choices_file = output / f"{basename}-choices.bin"
    state_file.write_bytes(state)
    choices_file.write_bytes(choices)
    counts = Counter((word >> (4*i)) & 15 for word, in iter_unpack("<I", choices) for i in range(8))
    print(f"{len(addresses)} addresses from {addresses[0]} through {addresses[-1]}, code multiplicities {dict(sorted(counts.items()))}")
    return state_file, choices_file


def window(output, start, count, stride=1):
    if count < 1 or stride < 1:
        raise ValueError("the window count and stride must both be positive")
    basename = f"odd-{start}-{count}"
    if stride != 1:
        basename += f"-step{stride}"
    return write_window(output, range(start, start+count*stride, stride), basename)


def dependency_window(output, start, count, stride, score, depth):
    if count < 1 or stride < 1 or score < 1 or depth < 0:
        raise ValueError("invalid dependency window dimensions")
    targets = range(start, start+count*stride, stride)
    addresses = sorted({s+j*score for s in targets for j in range(depth+1) if s+j*score < ADDRESS_COUNT})
    print(f"{count*(depth+1)} potential predecessor reads reduce to {len(addresses)} addresses")
    return write_window(output, addresses, f"dependencies-{start}-{count}-{stride}-{score}-{depth}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, help="prepared compressed reference terminal.cpp")
    parser.add_argument("--hard-bank", type=Path, help="checked quadratic hard table")
    parser.add_argument("--stage", type=int, default=1, help="one-based native stage to export")
    parser.add_argument("--stage-range", type=int, nargs=2, metavar=('FIRST','LAST'),
                        help="retain consecutive recorded checkpoints from one run")
    parser.add_argument("--expected", type=Path, help="verify exact identity with an existing checkpoint")
    parser.add_argument("--simplified", action="store_true", help="use ordinary hard stages and translation-only marked reads")
    parser.add_argument("--window", action="append", type=int, nargs=2, default=[], metavar=("START", "COUNT"))
    parser.add_argument("--stride-window", action="append", type=int, nargs=3, default=[],
                        metavar=("START", "COUNT", "STRIDE"))
    parser.add_argument("--dependency-window", action="append", type=int, nargs=5, default=[],
                        metavar=("START", "COUNT", "STRIDE", "SCORE", "DEPTH"))
    args = parser.parse_args()
    if args.stage_range is not None:
        if args.source is None or args.stage_range[0]<1 or args.stage_range[1]<args.stage_range[0]:
            parser.error('--stage-range requires a prepared source and a nonempty positive range')
        if args.expected or args.window or args.stride_window or args.dependency_window:
            parser.error('--stage-range is separate from individual checkpoint inspection')
    if args.source is not None:
        if args.hard_bank is None or args.stage < 1:
            parser.error("native export requires a hard bank and a positive stage")
        first,last = args.stage_range if args.stage_range is not None else (args.stage,None)
        export(args.output,args.source.resolve(),args.hard_bank,first,args.expected,args.simplified,last)
    elif args.hard_bank or args.expected or args.simplified:
        parser.error("--hard-bank, --expected and --simplified apply when --source is given")
    for start, count in args.window:
        window(args.output, start, count)
    for start, count, stride in args.stride_window:
        window(args.output, start, count, stride)
    for start, count, stride, score, depth in args.dependency_window:
        dependency_window(args.output, start, count, stride, score, depth)


if __name__ == "__main__":
    main()
