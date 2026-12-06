#!/usr/bin/env python3
"""Replay D9 bands 119–125 from sparse A8 and D3 readouts."""

import argparse
import csv
import gzip
import json
import mmap
import re
import struct
from dataclasses import asdict, replace
from pathlib import Path

from check_d9_terminal import (
    A8_WIDTH,
    HERE,
    WIDTH,
    Band,
    dyadic_square,
    ints,
    load_snapshot,
    offset,
    require,
    verify_record,
)


INDICES = tuple(range(119, 126))
# The four short extensions reuse the earlier harmonic/rectangle anchors.
HARMONIC_ORIGIN = {1106: 1096, 1117: 1108, 1129: 1119, 1142: 1131}


def extract_band(index, first, past, project, lane, a8):
    analytic = project / "OppermannP2" / "Analytic"

    def source(name, height=first):
        return (analytic / f"D9{name}{height}.lean").read_text(encoding="utf-8")

    numbers = source("TerminalNumbers")
    pairs = source("TerminalPairs")
    _, trim, split = ints(
        r"def top \(h : ℕ\) : ℕ := topRead topLane (\d+) h (\d+) (\d+)", numbers
    )
    (cutoff,) = ints(r"abbrev physical := HalfTable.Packed.TerminalCutoff(\d+)\.output", numbers)
    pair_cutoff, pair_step, pair_first, pair_j, pair_trim, pair_rows, pair_cols = ints(
        r"D9Terminal\.credit creditRead (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\s", pairs
    )
    require(
        (pair_cutoff, pair_first, pair_j, pair_trim) == (cutoff, first, 4 * (first + 1), trim),
        ("unexpected pair formula", index),
    )

    origin = HARMONIC_ORIGIN.get(first, first)
    harmonic_source = source("TerminalNumbers", origin)
    harmonic_groups = [int(value) for value in re.findall(r": harmonicGroup \d+ \d+=(\d+)", harmonic_source)]
    pair_groups = [int(value) for value in re.findall(r": rowCredit \d+=(\d+)", pairs)]
    require(harmonic_groups and len(pair_groups) == pair_rows, ("missing recorded grouped sums", index))
    (harmonic, refund) = sum(harmonic_groups), sum(pair_groups)

    if first <= 1117:
        (spatial,) = ints(r"def spatialLimit \(h : ℕ\) : ℕ := (\d+)", numbers)
        (spatial_sum,) = ints(r"theorem spatial_total_exact : \(.*?,spatial i\)=(\d+)", source("CoarseBudget", origin))
        require(spatial_sum == spatial, ("coarse spatial total", index, spatial_sum, spatial))
        values = ints(
            r"\(\((\d+)\+spatialLimit h\+top h:ℕ\):ℤ\) - dyadicSquareDebit \(4\*h\) \d+ scale\+(\d+)",
            numbers,
        )
        ranges = [[h, h + 1] for h in range(first, past)]
    else:
        comparison = source("CoarseEnvelope" if first == 1119 else "RunMargin")
        ranges = [list(map(int, pair))
                  for pair in re.findall(r"\(first:=(\d+)\) \(past:=(\d+)\)", comparison)]
        charged_harmonic, endpoint_spatial, charged_refund = ints(
            r"\(\((\d+)\+(\d+)\+top first:ℕ\):ℤ\)-1\+(\d+)\)", comparison
        )
        values = charged_harmonic, charged_refund
        (spatial_sum,) = ints(
            r"theorem runSpatial_total : \(.*?,runSpatial i\)=(\d+)", source("RunTable", origin)
        )
        if first == 1119:
            (spatial,) = ints(r"\(S:=(\d+)\)", source("CoarseConditional"))
            (reserve,) = ints(r"\((\d+):ℤ\) < \(\(rough h\*initialWord", comparison)
            require(spatial == endpoint_spatial + reserve and spatial_sum <= spatial,
                    ("altered spatial reserve", index))
        else:
            spatial = endpoint_spatial
            require(spatial_sum == spatial, ("run spatial total", index, spatial_sum, spatial))

    require(values == (harmonic, refund), ("mismatched harmonic or refund totals", index))
    band = Band(index, first, past, cutoff, trim, split, harmonic, refund,
                pair_step, pair_rows, pair_cols, spatial, 0, ranges)

    levels_source = source("CoarseLevels", origin)
    level_array = re.search(r"def levelsData : Array ℕ := #\[([^\]]*)\]", levels_source)
    require(level_array is not None, ("missing A8 level array", origin))
    levels = [int(word) for word in level_array[1].split(",")]
    require(len(levels) == split - cutoff // 4 and all(0 <= level < A8_WIDTH for level in levels),
            ("wrong A8 level range", index))
    snapshot = load_snapshot(a8, cutoff)
    a8_words = [struct.unpack_from("<Q", snapshot, 8 * (A8_WIDTH + l))[0] for l in levels]
    pair_words = [[lane(v, False, address) for _, _, v, _, _, address, _ in band.pair_grid(i)]
                  for i in range(pair_rows)]
    readouts = [[lane(cutoff, False, offset(h)),
                 [lane(cutoff, True, offset(h) + 4 * (q + 1)) for q in range(4 * split, trim)]]
                for h in range(first, past)]
    return {
        "band": asdict(band),
        "pair_words": pair_words,
        "a8_words": a8_words,
        "harmonic_group_totals": harmonic_groups,
        "pair_group_totals": pair_groups,
        "readouts": readouts,
        "spatial_sum": spatial_sum,
    }


def verify(record, cover):
    band = Band(**record["band"])
    require((band.start, band.stop) == cover[band.index], ("wrong covered heights", band.index))
    require(record["spatial_sum"] <= band.spatial, ("spatial total exceeds its charge", band.index))
    readouts = record["readouts"]
    require(len(readouts) == band.stop - band.start, ("wrong unit-cell readout count", band.index))

    unit_ranges = [[h, h + 1] for h in range(band.start, band.stop)]
    unit_record = dict(record, band=asdict(replace(band, ranges=unit_ranges)))
    cells = verify_record(unit_record)
    endpoint_record = dict(record, readouts=[readouts[h - band.start] for h, _ in band.ranges])
    endpoints = verify_record(endpoint_record)

    for endpoint in endpoints:
        _, first, past, _, gross, _, _, late, square, _, _ = endpoint
        for row in cells[first - band.start:past - band.start]:
            require(gross <= row[4] and late >= row[7] and square >= row[8],
                    ("endpoint does not cover its height", band.index, row[1]))
            require(dyadic_square(4 * row[1], band.cutoff) <= 1,
                    ("unexpected square charge", band.index, row[1]))
    return endpoints, cells


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE / "d9-middle-inputs.json.gz")
    parser.add_argument("--project", type=Path, help="extract from active Lean source tree")
    parser.add_argument("--lanes", type=Path, help="flat D3 little-endian lane archive")
    parser.add_argument("--a8", type=Path, help="directory containing compressed A8 snapshots")
    parser.add_argument("--output", type=Path, help="write exact endpoint margins")
    args = parser.parse_args()
    with (HERE / "d9-bands.tsv").open(newline="") as f:
        cover = {
            int(row["index"]): (int(row["source_start"]), int(row["source_stop"]))
            for row in csv.DictReader(f, delimiter="\t")
            if int(row["index"]) in INDICES
        }
    require(tuple(cover) == INDICES and all(cover[i][1] == cover[i + 1][0] for i in INDICES[:-1]),
            "invalid seven-band coverage")
    if args.project:
        require(args.lanes and args.a8, "extraction requires --lanes and --a8")
        with args.lanes.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as words:
            count, remainder = divmod(len(words), 16 * WIDTH)
            require(not remainder and count, "invalid D3 lane archive length")

            def lane(cutoff, upper, address):
                row = cutoff - 212
                require(0 <= row < count and 0 <= address < WIDTH, ("bad lane address", cutoff, address))
                return struct.unpack_from("<Q", words, 8 * ((2 * row + (not upper)) * WIDTH + address))[0]

            records = [extract_band(i, *cover[i], args.project, lane, args.a8) for i in INDICES]
    else:
        with gzip.open(args.input, "rt", encoding="utf-8") as f:
            records = json.load(f)

    require(tuple(record["band"]["index"] for record in records) == INDICES, "incomplete seven-band input")
    endpoints, cells = [], []
    for record in records:
        band_endpoints, band_cells = verify(record, cover)
        endpoints.extend(band_endpoints)
        cells.extend(band_cells)
        index = record["band"]["index"]
        print(f"Band {index}: minimum endpoint {min(r[-1] for r in band_endpoints)}, "
              f"minimum unit cell {min(r[-1] for r in band_cells)}")
    if args.project:
        payload = json.dumps(records, separators=(",", ":"), sort_keys=True).encode()
        args.input.write_bytes(gzip.compress(payload, mtime=0))
    if args.output:
        with args.output.open("w", newline="") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerow(("band", "height_start", "height_stop", "rough", "gross", "harmonic",
                             "spatial", "late", "square", "refund", "margin"))
            writer.writerows(endpoints)
    print(f"{len(records)} bands, {len(endpoints)} endpoint comparisons, {len(cells)} unit-cell comparisons")


if __name__ == "__main__":
    main()
