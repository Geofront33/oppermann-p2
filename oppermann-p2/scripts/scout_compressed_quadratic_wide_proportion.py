#!/usr/bin/env python3
"""Replay selected native sieve variants with a wide quotient before the minimum."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess

from check_compressed_quadratic_choices import substitute
from scout_compressed_quadratic_width16_ratio_profile import wide_ratio_source


def signed_at_chord(text):
    end = "        value = word(std::min<i128>(value, offer));\n\n"
    chord = """        if (m < last && a <= residual && residual <= a - D) {
          const i128 between = ceilProportion(i128(a-D-residual)*table[m][s]
                                              + i128(residual-a)*table[m+1][s], -D);
          value = word(std::min<i128>(value, between));
        }
"""
    return substitute(text, end, end.rstrip()+"\n"+chord)


def old_range_checked(text):
    original = "  return x < 0 ? x / d : (x + d - 1) / d;"
    checked = """  const i128 result = x < 0 ? x / d : (x + d - 1) / d;
  if (result < INT64_MIN || result > INT64_MAX)
    throw std::overflow_error("legacy proportional or chord quotient exceeded int64");
  return result;"""
    return substitute(text, original, checked)


def variants(mixed, wide16):
    mixed = wide_ratio_source(mixed)
    wide16 = wide_ratio_source(wide16)
    def channels(count):
        return substitute(mixed, "constexpr int channels = 4;",
                          f"constexpr int channels = {count};")
    def hard_occupancy(text):
        return substitute(text, "    apply_group(block, avoidPositive, avoidNegative);",
                          "    applyOccupied(window, avoidPositive, avoidNegative);")
    return {
        "2ch-mixed": channels(2),
        "3ch-mixed": channels(3),
        "3ch-mixed-5600": substitute(channels(3), "a < 6400 ? 2 : 4", "a < 5600 ? 2 : 4"),
        "4ch-legacy": old_range_checked(mixed),
        "2ch-width16-occupancy": hard_occupancy(wide16),
        "2ch-width16-signed-chord": signed_at_chord(wide16),
        "2ch-width16-both": signed_at_chord(hard_occupancy(wide16)),
    }


def check(name, source, headers, hard_bank, output):
    work = output / name
    work.mkdir(parents=True,exist_ok=True)
    if name!="4ch-legacy":
        source = substitute(source, 'tail("shared-compressed-tail.bin",',
                            'tail("/dev/null",')
        source = substitute(source, 'fees("compressed-fees.bin",',
                            'fees("/dev/null",')
    native = work / "terminal.cpp"
    native.write_text(source)
    executable = work / "terminal"
    seed = work / "lean-hard.bin"
    if seed.exists() or seed.is_symlink():
        if seed.resolve() != hard_bank.resolve():
            raise ValueError(f"unexpected hard bank already present for {name}")
    else:
        seed.symlink_to(hard_bank.resolve())
    subprocess.run([os.environ.get("CXX","c++"),"-std=c++20","-O3","-I",headers,
                    "-fsanitize=signed-integer-overflow","-fno-sanitize-recover=signed-integer-overflow",
                    native,"-o",executable],check=True)
    with (work / "budgets.log").open("w") as ledger:
        completed = subprocess.run([executable.resolve()],cwd=work,stdout=ledger,stderr=subprocess.STDOUT)
    rows = []
    for line in (work / "budgets.log").read_text().splitlines():
        fields = line.split()
        if len(fields)==3 and all(v.lstrip("-").isdigit() for v in fields):
            lo,hi,margin = map(int,fields)
            rows.append((margin,lo,hi))
    if len(rows)!=416 or completed.returncode != int(min(rows)[0] <= 0):
        raise ValueError(f"incomplete native run for {name}, exit {completed.returncode}")
    return name,min(rows),sum(1 for margin,_,_ in rows if margin>0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mixed",type=Path)
    parser.add_argument("wide16",type=Path)
    parser.add_argument("headers",type=Path)
    parser.add_argument("hard_bank",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--select",nargs="+")
    parser.add_argument("--jobs",type=int,default=1)
    args = parser.parse_args()
    options = variants(args.mixed.read_text(),args.wide16.read_text())
    names = args.select if args.select else options
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        running = [pool.submit(check,name,options[name],args.headers.resolve(),args.hard_bank,
                               args.output.resolve()) for name in names]
        for task in running:
            name,minimum,positive = task.result()
            print(name,minimum,f"{positive}/416 positive",flush=True)


if __name__ == "__main__":
    main()
