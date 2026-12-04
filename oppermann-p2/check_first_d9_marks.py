"""Audit the 192 marked bins of the first deficit cell using one physical lane."""

import argparse
import mmap
import runpy
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_adaptive import read_bounds
from check_dyadic_band import ARCHIVE, Q, build_programs, write_lanes
from check_dyadic_coarse import MASTER, WIDTH
from check_dyadic_fine import fine_mark_bound


PROJECT = Path(__file__).resolve().parent
A, Z, Y = 1956, 190, 955


def marked_bins(work, archive):
    path = PROJECT / "data" / "dyadic-deficit-levels.txt"
    row = next(line for line in path.read_text().splitlines() if int(line.split()[0]) == A)
    source = build_programs(work, archive, ("wheel_corners", "cofactors"))
    choices = work / "choices.txt"
    choices.write_text(row + "\n")
    _, prices = read_bounds(work, source, choices, A, A + 1, weighted_support=True)
    # The pair ledger is deliberately outside this audit. Only one cutoff lane is needed.
    lane = write_lanes(work, MASTER, WIDTH, Z, Z)
    offset = 2 * (MASTER - A) + 16
    weighted = runpy.run_path(str(source / "terminal.py"))["weighted"]
    rows = []
    with lane.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if len(data) != 2 * WIDTH * 8:
            raise ValueError("expected one aligned physical table at cutoff 190")
        with memoryview(data).cast("Q") as words:
            rough = Q - words[offset + WIDTH]
            for i, (model, spatial) in enumerate(prices[A, Z, Y], Z // 4):
                lo, hi = max(Z, 4 * i), min(Y, 4 * i + 4)
                physical = fine_mark_bound(words, offset, lo, hi, Y, weighted)
                chosen = min(physical, model + spatial)
                rows.append((i, 4 * lo, 4 * hi, model, spatial, physical, chosen))
    return rough, rows


def audit(rough, rows):
    first = rows[0]
    remaining = sum(row[-1] for row in rows[1:])
    physical = sum(row[-2] for row in rows)
    largest = max(rows[1:], key=lambda row: row[-1])
    largest_spatial = max(rows[1:], key=lambda row: row[-3])
    if (rough, len(rows), physical, remaining) != (
            8788309542489, 192, 9266343072092, 8607737164532
    ):
        raise ValueError("unexpected first-row physical values")
    if first != (47, 760, 768, 74436558361, 33720974, 74897360482, 74470279335):
        raise ValueError("unexpected first adaptive bin")
    if (largest[:3], largest[-1], largest_spatial[:3], largest_spatial[-3]) != (
            (48, 768, 784), 145844633331, (216, 3456, 3472), 1469964644
    ):
        raise ValueError("unexpected largest remaining contribution")
    print(f"Rough {rough}, all-physical marks {physical}, selected marks {first[-1]+remaining}.")
    print(f"First bit {first[0]} scores [{first[1]},{first[2]}): selected {first[-1]}, physical {first[-2]}.")
    print(f"Remaining selected marks {remaining}, largest bit {largest[0]} word {largest[-1]}.")
    print(f"Largest remaining spatial word {largest_spatial[-3]} at bit {largest_spatial[0]}.")


def write_ledger(path, rows):
    levels = next(
        list(map(int, line.split()[5:]))
        for line in (PROJECT / "data" / "dyadic-deficit-levels.txt").read_text().splitlines()
        if int(line.split()[0]) == A
    )
    if len(levels) != len(rows):
        raise ValueError("marked level count differs from the ledger")
    path.write_text(
        "".join("\t".join(map(str, (i, level, lo, hi, harmonic, spatial, physical, chosen))) + "\n"
                for level, (i, lo, hi, harmonic, spatial, physical, chosen) in zip(levels, rows)),
        encoding="utf-8",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--write-ledger", type=Path, help="write the untrusted per-bit word proposals")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-1956-marks-") as work:
        rough, rows = marked_bins(Path(work), args.archive.resolve())
        audit(rough, rows)
        if args.write_ledger is not None:
            write_ledger(args.write_ledger, rows)
