"""Emit the first D9 row's narrow width-509 slack-three replacements."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from check_dyadic_pair import multiply, up
from check_first_d9_weighted_cells import ARCHIVE, PROJECT, SCALE, Z, audited_trace


def parse(trace):
    cells = {}
    columns = {}
    for line in trace.splitlines():
        tag, *numbers = line.split("\t")
        i, *fields = map(int, numbers)
        if tag == "cell":
            cells[i, fields[0]] = tuple(fields[1:])
        else:
            columns[i] = tuple(fields)
    return cells, columns


def compare(before, after, ledger):
    previous, old_columns = parse(before)
    proposed, new_columns = parse(after)
    rows = []
    savings = 0
    for i, level, _, _, harmonic, _, physical, _ in ledger:
        _, q, skip, _, old_spatial = old_columns[i]
        _, new_q, _, _, new_spatial = new_columns[i]
        delta = min(harmonic + old_spatial, physical) - min(harmonic + new_spatial, physical)
        if delta == 0:
            continue
        if delta < 0 or level >= 509 or new_q != q:
            raise ValueError(f"unexpected slack-three change at {i}")
        r = q - 3
        if previous[i, r] == proposed[i, r]:
            raise ValueError(f"missing slack-three improvement at {i}")
        savings += delta
        norm = up(SCALE * 248 * Z, 400)
        baseline = skip * multiply(norm, 1) + sum(
            multiply(norm, previous[i, bit][-1]) for bit in range(skip, q)
        )
        rows.append((i, r, *proposed[i, r], new_spatial, baseline))
    if savings != 722056353:
        raise ValueError(f"unexpected savings {savings}")
    return "".join("\t".join(map(str, row)) + "\n" for row in rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--output", type=Path, default=PROJECT / "data" / "first-d9-slack3.tsv")
    args = parser.parse_args()
    before = (PROJECT / "data" / "first-d9-weighted-cells.tsv").read_text()
    ledger = [tuple(map(int, line.split())) for line in
              (PROJECT / "data" / "first-d9-mark-words.tsv").read_text().splitlines()]
    with TemporaryDirectory(prefix="oppermann-d9-slack-three-") as directory:
        after = audited_trace(Path(directory), args.archive.resolve(), slack_three_width=509)
    args.output.write_text(compare(before, after, ledger))
