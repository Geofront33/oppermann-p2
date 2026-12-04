#!/usr/bin/env python3
"""Measure first-residual candidates in the ordinary rebate-800 sieve."""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_quadratic_rebate800_ordinary_two import simplified_source
from check_quadratic_rebate800_wide_rows import PROFILE, fixed_intervals, source_for_intervals
from scout_quadratic_phase_merge import profile, substitute


NATIVE = (
    Path(__file__).resolve().parents[1]
    / "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/native-inputs"
)
BASELINE = "1600:1,2816:4,3200:4,6400:8"


def scout_source(source, intervals):
    code = source_for_intervals(source, intervals) if intervals else simplified_source(source)
    code = substitute(
        code,
        "bool allRows = false, archive = false;",
        "bool allRows = false, archive = false;\nint residualMode = 0;",
    )
    code = substitute(
        code,
        "archive = std::stoi(argv[4]) != 0;\n  for (int i = 5; i < argc; i += 2)",
        "archive = std::stoi(argv[4]) != 0;\n  residualMode = std::stoi(argv[5]);\n"
        "  for (int i = 6; i < argc; i += 2)",
    )
    start = code.index("            const int firstResidual = std::min(a,")
    stop = code.index("\n          }", start)
    original = code[start:stop].splitlines()
    quote = "\n".join("  " + line for line in original[1:])
    replacement = """            const int limit = (a - b) * (r + 1) / 2;
            const int original = std::min(a, limit);
            const auto offer = [&](int firstResidual) {
""" + quote + """
            };
            offer(original);
            if (residualMode >= 1 && original < limit)
              offer(limit);
            if (residualMode >= 2) {
              // The active two-hit bound changes at these breakpoints.
              const int lastKnot = std::min(occupancy, 5);
              for (int k = 3; k < lastKnot; ++k) {
                const int knot = a * (r + 1) / (k + 1);
                if (knot < original) {
                  offer(knot);
                  if (knot + 1 < original && a * (r + 1) % (k + 1) != 0)
                    offer(knot + 1);
                }
              }
            }"""
    return code[:start] + replacement + code[stop:]


def run(worker, work, schedule, mode, full, intervals):
    arguments = [
        worker, str(int(full)), "7440", "128", "0", str(mode),
        *(str(value) for pair in schedule for value in pair),
    ]
    result = subprocess.run(arguments, cwd=work, text=True, capture_output=True)
    columns = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
    expected = len(intervals) if intervals else 544 if full else 5
    if result.returncode not in (0, 1) or len(columns) != expected:
        raise RuntimeError(result.stderr or "incomplete sieve result")
    if intervals and [row[:2] for row in columns] != intervals:
        raise ValueError("unexpected score intervals")
    print(
        "mode", mode, result.stderr.splitlines()[0],
        "minimum", min(columns, key=lambda row: row[-1]),
        "rows", len(columns), "schedule", schedule, flush=True,
    )
    return columns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schedules", type=profile, nargs="*", default=[profile(BASELINE)])
    parser.add_argument("--mode", type=int, choices=(0, 1, 2), action="append")
    rows = parser.add_mutually_exclusive_group()
    rows.add_argument("--full", action="store_true", help="use the original 544 rows")
    rows.add_argument("--wide-rows", action="store_true", help="use the complete 172-row cover")
    parser.add_argument("--log-directory", type=Path)
    args = parser.parse_args()
    intervals = list(fixed_intervals(PROFILE)) if args.wide_rows else []
    if args.log_directory:
        args.log_directory.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="oppermann-residual-envelope-") as directory:
        work = Path(directory)
        source = work / "terminal.cpp"
        source.write_text(scout_source(NATIVE / "terminal.cpp", intervals))
        header = substitute(
            (NATIVE / "terminal_sieve.hpp").read_text(),
            "constexpr int D = -944;", "constexpr int D = -800;",
        )
        (work / "terminal_sieve.hpp").write_text(header)
        (work / "lean-hard.bin").symlink_to(NATIVE / "lean-hard.bin")
        worker = work / "terminal"
        subprocess.run([
            os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-I", str(NATIVE),
            "-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=signed-integer-overflow",
            source, "-o", worker,
        ], check=True)
        for index, schedule in enumerate(args.schedules, 1):
            for mode in args.mode or [0, 1]:
                rows = run(worker, work, schedule, mode, args.full, intervals)
                if args.log_directory:
                    output = args.log_directory / f"schedule-{index}-mode-{mode}.tsv"
                    output.write_text("".join("\t".join(map(str, row)) + "\n" for row in rows))


if __name__ == "__main__":
    main()
