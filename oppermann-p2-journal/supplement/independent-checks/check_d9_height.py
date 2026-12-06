#!/usr/bin/env python3
"""Recompute active binary-height D9 margins from directed inputs.

For scaled, edge and fixed-budget routes this reads the cofactor words
and the certified harmonic, spatial and refund budgets. The rectangular
estimates supplying the latter budgets are mathematical premises.
"""

import argparse
import csv
import mmap
import re
import struct
from collections import defaultdict
from pathlib import Path

from check_d9_terminal import HERE, Q, WIDTH, dyadic_square, ints, offset, product, require, weighted_mass


SCALED = re.compile(
    r"\(\(\(rough(?:At)? (\d+)\*initialWord \(4\*(\d+)\) (\d+)/scale:ℕ\):ℤ\)\s*-\s*"
    r"\(\((\d+)\+(\d+)\+(?:top|markAt) \d+:ℕ\):ℤ\)-\(\((\d+):ℕ\):ℤ\)"
    r"\+\(\((\d+):ℕ\):ℤ\)\)\s*=\s*(\d+)\s*:= by"
)
EDGE = re.compile(
    r"\(\(\(rough\*initialWord (\d+) (\d+)/scale:ℕ\):ℤ\)\s*-\s*"
    r"\(\((\d+)\+(\d+)\+marked:ℕ\):ℤ\)-\(\((\d+):ℕ\):ℤ\)"
    r"\+\(\((\d+):ℕ\):ℤ\)\)\s*=\s*(\d+)\s*:= by"
)
FIXED = re.compile(
    r"\(\((\d+)\+spatialLimit h\+top h:ℕ\):ℤ\) - dyadicSquareDebit \(4\*h\) (\d+) scale\+(\d+)"
)
DEFAULT = range(106, 119)
FIELDS = (
    "band", "first", "past", "cutoff", "trim", "split", "harmonic", "spatial", "square",
    "refund", "cofactor_lower", "cofactor_upper", "expected", "source",
)


def verify_row(row):
    band, first, past, z, y, split, harmonic, spatial, square, refund, lower = (
        int(row[key]) for key in FIELDS[:11]
    )
    upper = [int(word) for word in row["cofactor_upper"].split(",")]
    require(0 <= lower <= Q and len(upper) == y - 4 * split and
            all(n >= 0 for n in (harmonic, spatial, square, refund, *upper)),
            ("invalid D9 input", band, first))
    require(first < past and 2 * y <= 4 * past < 3 * y and square >= dyadic_square(4 * first, z),
            ("invalid height comparison", band, first))
    gross = (Q - lower) * (Q * (3 * y - 4 * past) // y) // Q
    late = sum(product(weighted_mass(4 * q, 4 * (q + 1), y), Q + word)
               for q, word in enumerate(upper, 4 * split))
    margin = gross - harmonic - spatial - late - square + refund
    require(margin > 0 and (not row["expected"] or margin == int(row["expected"])),
            ("D9 margin differs from active comparison", band, first, margin, row["expected"]))
    return band, first, past, margin


def readouts(lane, index, first, past, z, y, split, harmonic, spatial, square, refund, expected, file):
    cofactor = (lane(z, False, offset(first)), ",".join(
        str(lane(z, True, offset(first) + 4 * (q + 1))) for q in range(4 * split, y)
    ))
    return dict(zip(FIELDS, (index, first, past, z, y, split, harmonic, spatial,
                             square, refund, *cofactor, expected, file)))


def setup(root, stamp):
    path = root / f"D9TerminalNumbers{stamp}.lean"
    text = path.read_text()
    (z,) = ints(r"abbrev physical := HalfTable.Packed.TerminalCutoff(\d+)\.output", text)
    y, split = ints(r"def top \(h : ℕ\) : ℕ := topRead topLane \d+ h (\d+) (\d+)", text)
    return z, y, split, text


def scaled_rows(root, lane, index, h):
    z, y, split, _ = setup(root, f"{h}Wide")
    for module in (f"D9CoarseVerified{h}Wide", f"D9CoarseScaled{h}Wide"):
        text = (root / f"{module}.lean").read_text()
        found = list(SCALED.finditer(text))
        require(found, ("no scaled comparisons", module))
        for m in found:
            first, past, trim, harm, space, square, refund, expected = map(int, m.groups())
            require(trim == y, ("scaled trim mismatch", module, first))
            yield readouts(lane, index, first, past, z, y, split, harm, space,
                           square, refund, expected, module)


def edge_row(root, lane, index, h):
    name = f"D9CoarseVerified{h}Edge"
    text = (root / f"{name}.lean").read_text()
    start, y, split = ints(r"def marked : ℕ := topRead markedTape \d+ (\d+) (\d+) (\d+)", text)
    past, trim, harm, space, square, refund, expected = ints(EDGE, text)
    require(start == h and past == 4 * (h + 1) and trim == y, ("edge mismatch", h))
    return readouts(lane, index, start, h + 1, 374, y, split, harm,
                    space, square, refund, expected, name)


def constant_budget_rows(root, lane, index, h, stop):
    z, y, split, text = setup(root, h)
    (space,) = ints(r"def spatialLimit \(h : ℕ\) : ℕ := (\d+)\b", text)
    if h == 1074:
        name = "D9WeightedBand1074Raised"
        text = (root / f"{name}.lean").read_text()
        past, trim, harm, anchored, refund = ints(
            r"have endpoint .*\*initialWord \(4\*(\d+)\) (\d+)/scale:ℕ\):ℤ\) -\s*"
            r"\(\((\d+)\+spatialLimit (\d+)\+top \d+:ℕ\):ℤ\) - 1\+(\d+)", text,
        )
        require((trim, anchored) == (y, h), "1074 anchor mismatch")
        yield readouts(lane, index, h, past, z, y, split, harm, space, 1, refund, "", name)
        text = text.split("private theorem late_margin", 1)[1]
        h = past
    else:
        name = f"D9TerminalNumbers{h}"
    harm, cutoff, refund = ints(FIXED, text)
    require(z == cutoff, ("constant spatial cutoff mismatch", h))
    for first in range(h, stop):
        yield readouts(lane, index, first, first + 1, z, y, split, harm, space,
                       dyadic_square(4 * first, z), refund, "", name)


def extract_row_block(root, lane, index, h, stop):
    if index == 109:
        yield edge_row(root, lane, index, h)
    elif index == 110:
        yield from scaled_rows(root, lane, index, h)
        yield edge_row(root, lane, index, stop - 1)
    elif index == 113:
        for first in (1014, 1026, 1037, 1048, 1058, 1067):
            yield from scaled_rows(root, lane, index, first)
    elif index <= 113:
        yield from scaled_rows(root, lane, index, h)
    else:
        yield from constant_budget_rows(root, lane, index, h, stop)


def extract(args, cover, wanted):
    root = args.project / "OppermannP2" / "Analytic"
    with args.lanes.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as words:
        count, partial = divmod(len(words), 16 * WIDTH)
        require(not partial and count > 0, "incorrect D3 archive geometry")

        def lane(cutoff, upper, address):
            cut = cutoff - args.lane_origin
            require(0 <= cut < count and 0 <= address < WIDTH and address % 4 == 0,
                    ("invalid D3 lane address", cutoff, address))
            return struct.unpack_from("<Q", words, 8 * ((2 * cut + (not upper)) * WIDTH + address))[0]

        rows = []
        for index in sorted(wanted):
            first, past = (int(cover[index][key]) for key in ("source_start", "source_stop"))
            rows.extend(extract_row_block(root, lane, index, first, past))
    return rows


def check_rows(rows, cover, indices):
    comparisons = defaultdict(list)
    for row in rows:
        index, first, past, margin = verify_row(row)
        require(index in indices, ("unexpected band", index))
        comparisons[index].append((first, past, margin))
    require(comparisons.keys() == indices, ("missing bands", sorted(indices - comparisons.keys())))
    for index, cells in sorted(comparisons.items()):
        start, stop = (int(cover[index][key]) for key in ("source_start", "source_stop"))
        for first, past, _ in cells:
            require(start == first < past <= stop, ("gap in binary-height replay", index, start))
            start = past
        require(start == stop, ("incomplete binary-height replay", index))
        print(f"Band {index}: min directed margin {min(row[-1] for row in cells)}")
    print(f"{len(indices)} D9 binary-height bands, {sum(map(len, comparisons.values()))} positive comparisons")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE / "d9-height-inputs.tsv")
    parser.add_argument("--bands", type=int, nargs="+")
    parser.add_argument("--project", type=Path, help="extract from active source tree")
    parser.add_argument("--lanes", type=Path)
    parser.add_argument("--lane-origin", type=int, default=212)
    args = parser.parse_args()
    wanted = set(args.bands or DEFAULT)
    require(wanted <= set(DEFAULT), "unsupported binary-height band")
    with (HERE / "d9-bands.tsv").open(newline="") as source:
        cover = {int(row["index"]): row for row in csv.DictReader(source, delimiter="\t")}
    if args.project:
        require(args.lanes is not None, "source extraction requires --lanes")
        rows = extract(args, cover, wanted)
    else:
        with args.input.open(newline="") as source:
            rows = [row for row in csv.DictReader(source, delimiter="\t") if int(row["band"]) in wanted]
    check_rows(rows, cover, wanted)
    if args.project:
        with args.input.open("w", newline="") as output:
            writer = csv.DictWriter(output, FIELDS, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)


if __name__ == "__main__":
    main()
