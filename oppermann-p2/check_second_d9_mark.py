"""Extract the second marked column and its chosen rectangle branches."""

import argparse
import mmap
import os
import runpy
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_adaptive import read_bounds
from check_dyadic_band import ARCHIVE, Q, build_programs, write_lanes
from check_dyadic_coarse import MASTER, WIDTH
from check_dyadic_fine import fine_mark_mass
from check_dyadic_pair import multiply


PROJECT = Path(__file__).resolve().parent
A, Z, Y, BIT = 1956, 190, 955, 48


def replay(work, archive):
    row = next(
        line for line in (PROJECT / "data" / "dyadic-deficit-levels.txt").read_text().splitlines()
        if int(line.split()[0]) == A
    )
    a, z, y, penalty, focus, *levels = map(int, row.split())
    level = levels[BIT - Z // 4]
    source = build_programs(work, archive, ("wheel_corners", "cofactors"))
    choices = work / "choices.txt"
    choices.write_text(row + "\n")
    _, prices = read_bounds(work, source, choices, A, A + 1, weighted_support=True)
    program = work / "second_d9_trace"
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-fsanitize=signed-integer-overflow",
         "-fno-sanitize-recover=signed-integer-overflow", "-I", source,
         PROJECT / "second_d9_mark_trace.cpp", "-o", program],
        check=True,
    )
    command = " ".join(map(str, (a, z, y, penalty, focus, BIT, level))) + "\n"
    trace = subprocess.check_output([program], input=command, text=True)
    terms = {fields[0]: tuple(map(int, fields[1:])) for line in trace.splitlines()
             if (fields := line.split("\t"))[0] != "rectangle"}
    harmonic, spatial = prices[A, Z, Y][BIT - Z // 4]
    if (terms["harmonic"][-1], terms["spatial"][-1]) != (harmonic, spatial):
        raise ValueError("traced C++ component differs from the original model")

    offset = 2 * (MASTER - A) + 16
    weighted = runpy.run_path(str(source / "terminal.py"))["weighted"]
    lane = write_lanes(work, MASTER, WIDTH, Z, Z)
    physical = []
    with lane.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != 2 * WIDTH * 8:
            raise ValueError("expected a single physical table")
        with memoryview(data).cast("Q") as words:
            for v in range(4 * BIT + 1, 4 * (BIT + 1) + 1):
                address = offset + 4 * v
                coarse = multiply(weighted(v, Y), Q + words[address])
                fine = sum(
                    multiply(fine_mark_mass(s, Y), Q + words[offset + s])
                    for s in range(4 * (v - 1) + 1, 4 * v + 1)
                )
                physical.append((v, address - 3, address, coarse, fine, min(coarse, fine)))
    selected = sum(p[-1] for p in physical)
    if (harmonic, spatial, selected) != (145752776191, 91857140, 146901877067):
        raise ValueError("unexpected second marked bin prices")
    tail = "".join("physical\t" + "\t".join(map(str, p)) + "\n" for p in physical)
    return trace + tail + f"totals\t{harmonic}\t{spatial}\t{selected}\t{min(harmonic+spatial, selected)}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-1956-second-mark-") as work:
        print(replay(Path(work), args.archive.resolve()), end="")
