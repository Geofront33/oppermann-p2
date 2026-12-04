"""Regenerate the exact first-row weighted rectangle-method certificate."""

import argparse
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_adaptive import read_bounds
from check_dyadic_band import ARCHIVE, build_programs
from check_dyadic_pair import multiply, up


PROJECT = Path(__file__).resolve().parent
ANCHOR, Z, Y = 1956, 190, 955
SCALE = 2**43


def audited_trace(work, archive, *, slack_three_width=0):
    row = next(
        line for line in (PROJECT / "data" / "dyadic-deficit-levels.txt").read_text().splitlines()
        if line.startswith(f"{ANCHOR} ")
    )
    _, _, _, penalty, focus, *levels = map(int, row.split())
    if (penalty, focus, len(levels)) != (22, 16, 192):
        raise ValueError("unexpected first D9 parameters")
    source = build_programs(work, archive, ())
    choices = work / "first-row.txt"
    choices.write_text(row + "\n")
    _, archived = read_bounds(work, source, choices, ANCHOR, ANCHOR + 1, weighted_support=True)
    executable = work / "first_d9_weighted_cells"
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-fsanitize=signed-integer-overflow",
         "-fno-sanitize-recover=signed-integer-overflow", "-I", source,
         PROJECT / "first_d9_weighted_cells.cpp", "-o", executable], check=True,
    )
    trace = subprocess.check_output([executable, str(slack_three_width)], input=row + "\n", text=True)
    norm = up(SCALE * 248 * Z, 400)
    cells = {}
    columns = {}
    for line in trace.splitlines():
        tag, *numbers = line.split("\t")
        i, *fields = map(int, numbers)
        if tag == "cell":
            cells.setdefault(i, []).append(fields)
        elif tag == "column":
            if i in columns:
                raise ValueError("duplicate column")
            columns[i] = fields
        else:
            raise ValueError("unknown record")
    selected_total = 0
    ledger = [tuple(map(int, line.split())) for line in
              (PROJECT / "data" / "first-d9-mark-words.tsv").read_text().splitlines()]
    for i, level, _, _, harmonic, spatial, physical, _ in ledger:
        expected_q = (level + 3) // 4
        expected_skip = min(expected_q, max(0, ANCHOR // 8 + 1 - i - 22))
        c_level, q, skip, h, s = columns[i]
        if (c_level, q, skip, h) != (level, expected_q, expected_skip, harmonic):
            raise ValueError(f"unexpected column geometry at {i}")
        if [fields[0] for fields in cells.get(i, [])] != list(range(skip, q)):
            raise ValueError(f"incomplete moduli at {i}")
        price = skip * multiply(norm, 1) + sum(multiply(norm, fields[-1]) for fields in cells.get(i, []))
        cap = up(SCALE * (Y - max(Z, 4 * i)), Y)
        if s != multiply(cap, price) or archived[ANCHOR, Z, Y][i - Z // 4] != (h, spatial):
            raise ValueError(f"unexpected directed sums at {i}")
        selected_total += min(h + s, physical)
    expected = {0: 8684175671288, 509: 8683453614935}[slack_three_width]
    if selected_total != expected:
        raise ValueError(f"unexpected selected total {selected_total}")
    return trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--output", type=Path, default=PROJECT / "data" / "first-d9-weighted-cells.tsv")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oppermann-weighted-d9-first-") as work:
        args.output.write_text(audited_trace(Path(work), args.archive.resolve()))
