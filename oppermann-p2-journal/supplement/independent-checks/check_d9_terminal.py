#!/usr/bin/env python3
"""Replay the D9 terminal margin from sparse cofactor, A8 and rectangle inputs.

The default run reads the portable sparse input. Extraction also needs the
active source tree, the original little-endian D3 lanes and the A8 snapshots.
"""

import argparse
import csv
import gzip
import json
import mmap
import re
import struct
import subprocess
from dataclasses import asdict, dataclass
from functools import lru_cache
from math import isqrt
from pathlib import Path


HERE = Path(__file__).resolve().parent
Q = 1 << 43
WIDTH = 28913
A8_WIDTH = 28252
HEIGHT_WORDS = (
    8796093022208, 6782714940073, 5230188203118, 4033026432885,
    3109888511976, 2398051864491, 1849150772654, 1425890169699,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(x, y):
    return -(-x // y)


def product(x, y):
    return ceil_div(x * y, Q)


def fraction(x, y):
    return ceil_div(Q * x, y)


def ceil_sqrt(x):
    root = isqrt(x)
    return root + (root * root < x)


def root_word(x):
    return ceil_sqrt(x * Q)


def power_encloses(word, numerator, denominator):
    # Compare word/Q >= 2^(numerator/denominator) by integer powers.
    integer = word**denominator
    return (integer >= (Q**denominator << numerator) if numerator >= 0
            else integer << -numerator >= Q**denominator)


def weighted_mass(a, b, y):
    d = b - a
    log_floor = 69 * a // 1600
    mass = ceil_div(Q * d, a) - Q * d**2 // (2 * a**2)
    mass += ceil_div(Q * d**3, 3 * a**3) + ceil_div(650 * Q, log_floor**5)
    return min(product(fraction(4 * y - a, 4 * y), mass), mass - Q * d // (4 * y))


@lru_cache(maxsize=None)
def prime_mass_step(a):
    return max(0, Q // a - ceil_div(Q, 2 * a**2) - ceil_div(650 * Q, (69 * a // 400)**5))


def prime_mass(a, b):
    return sum(prime_mass_step(i) for i in range(a, b))


def dyadic_square(a, z):
    near, far = (1 << (z // 4)) - 1, 1 << (a // 24)
    return ceil_div(31 * z * Q * (far + 2 * near), 50 * near * far)


def offset(h):
    return 2 * (14432 - 4 * h) + 16


def box_cost(h, z, y, i, level, choice):
    mode, shift, d0, d1, d2, length, lag = choice
    first = max(0, h // 2 + 1 - (i + 22))
    last = (level + 3) // 4 - 3
    require(mode in range(4) and 9 <= level and first <= last, ("rectangle support", h, i))
    on_prime = mode % 2
    p, t = (i, last) if on_prime else (last, i)
    require((shift == p if mode < 2 else
             1 <= shift <= min(p, 4096) and (on_prime or shift <= first)),
            ("rectangle shift", h, i))
    for word, numerator, denominator in (
        (d0, 8 * (p + t) - 4 * shift - 4 * h, 8),
        (d1, 32 * (p + t) - 16 * t + 8 * shift - 8 * p - 12 * h, 32),
        (d2, 32 * (p + t) + 8 * p - 8 * shift - 20 * h, 32),
        (length, shift - p, 1),
    ):
        require(power_encloses(word, numerator, denominator), ("rectangle power", h, i))
    rho = fraction(1001, 690 * i)
    tau = fraction(623, 1000) if first >= 15 else Q
    outer = root_word(product(rho, tau))
    if mode < 2:
        density = rho if on_prime else tau
        rt = root_word(density)
        price = product(outer, ceil_div(255 * d0, 100) +
                        product(rt, ceil_div(66 * d1, 10)) +
                        product(root_word(rt), ceil_div(2782 * d2, 100)))
    else:
        positive, negative = fraction(4, 15), fraction(4, 3)
        if on_prime:
            require(power_encloses(lag, -shift, 8), ("lag power", h, i))
            positive = min(positive, ceil_div(385 * min(Q, fraction(200, 69 * shift)), 1000))
            negative = min(negative, lag + fraction(1600, 207 * shift))
        d = ceil_div(255 * d0, 100)
        e = ceil_div(972 * product(root_word(positive), d1), 100)
        f = ceil_div(2620 * product(root_word(negative), d2), 100)
        price = product(outer, product(root_word(Q + length), ceil_sqrt(d*d + e*e + f*f)))
    norm = fraction(248 * z, 400)
    weight = fraction(y - max(z, 4 * i), y)
    return product(weight, first * product(norm, 1 if h % 2 else 2)
                   + (6 if mode == 2 else 4) * product(norm, price))


@dataclass(frozen=True)
class Band:
    index: int
    start: int
    stop: int
    cutoff: int
    trim: int
    split: int
    harmonic: int
    refund: int
    pair_step: int
    pair_rows: int
    pair_cols: int
    spatial: int
    spatial_rounding: int
    ranges: list

    def pair_grid(self, row):
        v = 8 * (self.cutoff // 8 + 1 + row)
        a = max(self.cutoff, v - 8)
        for j in range(self.pair_cols):
            b = a if j == 0 else v + self.pair_step * (j - 1)
            w = v + self.pair_step * j
            address = offset(self.start) + 4 * (v + w)
            gap = 4 * (self.start + 1) - self.trim - v - w
            if address < WIDTH and gap > 0:
                yield j, a, v, b, w, address, gap


def exact_refund(band, words):
    match = []
    require(len(words) == band.pair_rows, ("wrong pair row count", band.index))
    norm = 27**4
    for i, row in enumerate(words):
        expected = list(band.pair_grid(i))
        require(len(row) == len(expected), ("wrong pair row width", band.index, i))
        total = 0
        for word, (j, a, v, b, w, _, gap) in zip(row, expected):
            left = prime_mass(a, v)
            second = max(0, left - 1) if j == 0 else prime_mass(b, w)
            denom = Q**2 * v * (norm + 11) * band.trim * (2 if j == 0 else 1)
            total += left * second * max(0, Q - word) * band.cutoff * norm * gap // denom
        match.append(total)
    return match


def expand_harmonic(band, words):
    first = band.cutoff // 4
    require(len(words) == band.split - first, ("wrong harmonic row count", band.index))
    return [
        product(weighted_mass(max(4 * band.cutoff, 16 * i), 16 * (i + 1), band.trim),
                Q + ceil_div(word, 32))
        for i, word in enumerate(words, first)
    ]


def verify_record(record):
    band = Band(**record["band"])
    require(0 < band.start < band.stop and 0 < band.cutoff < band.trim and
            band.spatial >= 0 and band.spatial_rounding >= 0, ("invalid band", band.index))
    pair_totals = exact_refund(band, record["pair_words"])
    require(pair_totals == record["pair_group_totals"] and sum(pair_totals) == band.refund,
            ("active pair group mismatch", band.index))
    harmonic = expand_harmonic(band, record["a8_words"])
    chunks = [sum(harmonic[i:i + 32]) for i in range(0, len(harmonic), 32)]
    require(chunks == record["harmonic_group_totals"] and sum(harmonic) == band.harmonic,
            ("active harmonic group mismatch", band.index))
    if band.spatial_rounding:
        levels, choices = record["levels"], record["choices"]
        require(len(choices) == len(levels) == band.spatial_rounding,
                ("wrong spatial input count", band.index))
        total = sum(box_cost(band.start, band.cutoff, band.trim, i, level, choice)
                    for i, (level, choice) in enumerate(zip(levels, choices), band.cutoff // 4))
        require(total == band.spatial, ("active spatial anchor mismatch", band.index, total))
    position = band.start
    margins = []
    require(len(record["readouts"]) == len(band.ranges), ("wrong endpoint count", band.index))
    for (start, stop), (lower, upper) in zip(band.ranges, record["readouts"]):
        require(start == position and start < stop <= band.stop, ("incomplete band", band.index))
        require(0 <= lower <= Q and len(upper) == band.trim - 4 * band.split
                and all(w >= 0 for w in upper), ("invalid cofactor readout", band.index))
        top = sum(product(weighted_mass(4 * q, 4 * (q + 1), band.trim), Q + word)
                  for q, word in enumerate(upper, 4 * band.split))
        delta = start - band.start
        factor = ceil_div(HEIGHT_WORDS[delta % 8], 1 << (3 * (delta // 8)))
        cost = product(factor, band.spatial) + band.spatial_rounding if band.spatial_rounding else band.spatial
        require(2 * band.trim <= 4 * stop < 3 * band.trim,
                ("invalid comparison parameters", band.index, start))
        gross = (Q - lower) * (Q * (3 * band.trim - 4 * stop) // band.trim) // Q
        square = dyadic_square(4 * start, band.cutoff)
        margin = gross - band.harmonic - cost - top - square + band.refund
        require(margin > 0, ("nonpositive D9 comparison", band.index, start, margin))
        margins.append([band.index, start, stop, Q - lower, gross, band.harmonic, cost,
                        top, square, band.refund, margin])
        position = stop
    require(position == band.stop, ("incomplete band", band.index, position))
    return margins


def ints(pattern, text):
    match = re.search(pattern, text)
    if match is None:
        raise ValueError(f"Unknown source layout for {pattern!r}")
    return tuple(map(int, match.groups()))


def load_snapshot(directory, cutoff):
    path = directory / f"{cutoff}.bin"
    if path.is_file():
        data = path.read_bytes()
    else:
        data = subprocess.check_output(["zstd", "-q", "-dc", str(path) + ".zst"])
    require(len(data) == 16 * A8_WIDTH, ("invalid A8 snapshot length", cutoff))
    return data


def extract_band(index, h, stop, root, lane, a8):
    analytic = root / "OppermannP2" / "Analytic"
    numbers = (analytic / f"D9TerminalNumbers{h}.lean").read_text()
    pairs = (analytic / f"D9TerminalPairs{h}.lean").read_text()
    _, y, split = ints(r"def top \(h : ℕ\) : ℕ := topRead topLane (\d+) h (\d+) (\d+)", numbers)
    (z,) = ints(r"abbrev physical := HalfTable.Packed.TerminalCutoff(\d+)\.output", numbers)
    zn, step, origin, j, yn, rows, cols = ints(
        r"D9Terminal\.credit creditRead (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\s", pairs)
    require((zn, origin, j, yn) == (z, h, 4 * (h + 1), y), ("pair formula mismatch", index))
    group_totals = [int(m) for m in re.findall(r": harmonicGroup \d+ \d+=(\d+)", numbers)]
    levels_source = h
    if not group_totals and h == 1154:
        linked = (analytic / "D9TerminalNumbers1144.lean").read_text()
        group_totals = [int(m) for m in re.findall(r": harmonicGroup \d+ \d+=(\d+)", linked)]
        levels_source = 1144
    group_pairs = [int(m) for m in re.findall(r": rowCredit \d+=(\d+)", pairs)]
    require(len(group_pairs) == rows and group_totals, ("missing active comparison data", index))
    spatial_rounding = 0
    if h in {1144, 1154, 1156}:
        prefix = "D9CoarseEnvelope" if h == 1156 else "D9RunMargin"
        comparison = (analytic / f"{prefix}{h}.lean").read_text()
        ranges = [list(map(int, m)) for m in re.findall(r"\(first:=(\d+)\) \(past:=(\d+)\)", comparison)]
        harmonic, spatial, refund = ints(
            r"\(\((\d+)\+(\d+)\+top first:ℕ\):ℤ\)-1\+(\d+)\)", comparison)
    else:
        comparison = numbers
        ranges = [[height, height + 1] for height in range(h, stop)]
        anchor, spatial, spatial_rounding = ints(
            r"def spatialLimit \(h : ℕ\) : ℕ := BrunBudget.productWord \(heightWord \(h-(\d+)\)\) (\d+)\+(\d+)",
            numbers,
        )
        require(anchor == h and spatial_rounding == split - z // 4,
                ("spatial formula mismatch", index))
        harmonic, refund = ints(
            r"\(\((\d+)\+spatialLimit h\+top h:ℕ\):ℤ\) - dyadicSquareDebit \(4\*h\) \d+ scale\+(\d+)",
            comparison,
        )
    recorded = sum(group_totals), sum(group_pairs)
    require(recorded == (harmonic, refund), ("source total mismatch", index, recorded))
    band = Band(index, h, stop, z, y, split, harmonic, refund, step, rows, cols,
                spatial, spatial_rounding, ranges)
    if h in {1144, 1154, 1156}:
        source = (analytic / f"D9CoarseLevels{levels_source}.lean").read_text()
        body = re.search(r"def levelsData : Array ℕ := #\[([^\]]*)\]", source)
        require(body is not None, ("missing coarse levels", index))
        levels = [int(word) for word in body[1].split(",")]
    else:
        raw_levels = (root / "data" / f"terminal-{levels_source}.levels").read_bytes()
        levels = list(struct.unpack(f"<{split - z // 4}H", raw_levels))
    require(len(levels) == split - z // 4 and all(0 <= l < A8_WIDTH for l in levels),
            ("invalid A8 levels", index))
    snapshot = load_snapshot(a8, z)
    a8_words = [struct.unpack_from("<Q", snapshot, 8 * (A8_WIDTH + l))[0] for l in levels]
    pair_words = [[lane(v, False, address) for _, _, v, _, _, address, _ in band.pair_grid(i)]
                  for i in range(rows)]
    readouts = [[lane(z, False, offset(start)),
                 [lane(z, True, offset(start) + 4 * (q + 1)) for q in range(4 * split, y)]]
                for start, _ in ranges]
    record = {
        "band": asdict(band), "pair_words": pair_words, "a8_words": a8_words,
        "harmonic_group_totals": group_totals, "pair_group_totals": group_pairs,
        "readouts": readouts,
    }
    if spatial_rounding:
        path = root / "data" / f"terminal-{h}.spatial.tsv"
        record["levels"] = levels
        record["choices"] = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    return record


def extract(args, selected):
    path = args.lanes
    with path.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as lanes:
        rows, remainder = divmod(len(lanes), 16 * WIDTH)
        require(not remainder and rows > 0, "invalid D3 lane file size")

        def lane(cutoff, upper, address):
            cut = cutoff - args.lane_origin
            require(0 <= cut < rows and 0 <= address < WIDTH and address % 4 == 0,
                    ("invalid D3 lane address", cutoff, address))
            return struct.unpack_from("<Q", lanes, 8 * ((2 * cut + (not upper)) * WIDTH + address))[0]

        result = []
        for index, band in selected.items():
            first, past = (int(band[key]) for key in ("source_start", "source_stop"))
            result.append(extract_band(index, first, past, args.project, lane, args.a8))
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE / "d9-terminal-inputs.json.gz")
    parser.add_argument("--bands", type=int, nargs="+", help="test only the specified band indices")
    parser.add_argument("--project", type=Path, help="extract from active source tree")
    parser.add_argument("--lanes", type=Path)
    parser.add_argument("--lane-origin", type=int, default=212)
    parser.add_argument("--a8", type=Path)
    parser.add_argument("--output", type=Path, help="write exact margin comparison TSV")
    args = parser.parse_args()
    indices = set(args.bands or range(126, 182))
    with (HERE / "d9-bands.tsv").open(newline="") as source:
        cover = {int(row["index"]): row for row in csv.DictReader(source, delimiter="\t")}
    require(indices and indices <= set(range(126, 182)), "terminal replay expects bands 126 through 181")
    if args.project:
        require(args.lanes and args.a8, "source extraction requires --lanes and --a8")
        records = extract(args, {i: cover[i] for i in sorted(indices)})
    else:
        with gzip.open(args.input, "rt", encoding="utf-8") as data:
            records = [row for row in json.load(data) if row["band"]["index"] in indices]
    seen = set()
    margins = []
    for record in records:
        band = record["band"]
        index = band["index"]
        row = cover[index]
        require(index not in seen and (band["start"], band["stop"]) ==
                tuple(int(row[key]) for key in ("source_start", "source_stop")),
                ("range mismatch", index))
        margins.extend(verify_record(record))
        seen.add(index)
    require(seen == indices, ("missing terminal band", sorted(indices - seen)))
    if args.project:
        payload = json.dumps(records, separators=(",", ":"), sort_keys=True).encode()
        args.input.write_bytes(gzip.compress(payload, mtime=0))
    if args.output:
        with args.output.open("w", newline="") as output:
            writer = csv.writer(output, delimiter="\t", lineterminator="\n")
            writer.writerow(("band", "height_start", "height_stop", "rough", "gross", "harmonic",
                             "spatial", "late", "square", "refund", "margin"))
            writer.writerows(margins)
    for index in sorted(seen):
        print(f"Band {index}: min directed margin {min(row[-1] for row in margins if row[0] == index)}")
    print(f"{len(seen)} D9 terminal bands, {len(margins)} positive exact comparisons")


if __name__ == "__main__":
    main()
