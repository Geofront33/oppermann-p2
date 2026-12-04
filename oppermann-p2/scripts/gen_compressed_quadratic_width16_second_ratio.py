#!/usr/bin/env python3
"""Archive the common ratio window reached from the second width-16 group."""

import argparse
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack

from gen_compressed_quadratic_width16_window import signed


CHILD = 29451
LANES = 32
PARENT = 27819
Q = 2**43


def generate(first, second, output):
    report = (second / "group.txt").read_text()
    parameters = list(map(int, report.split()))
    if parameters[:3] != [1632, 65, 39] or CHILD != PARENT+parameters[0]:
        raise ValueError("unexpected second group")
    old = [tuple(map(signed, row)) for row in iter_unpack("<10Q", (first / "checkpoint.bin").read_bytes())]
    saved = [tuple(map(signed, row)) for row in iter_unpack("<10Q", (second / "checkpoint.bin").read_bytes())]
    selected = [word for word, in iter_unpack("<I", (second / "offer-choices.bin").read_bytes())]
    columns = []
    for m in range(2, 7):
        prices = []
        for s in range(CHILD, CHILD+LANES):
            anchor = 34009-s
            target = anchor+944*(m-1)
            prices.append(-((-target*old[s][4])//anchor))
        columns.append(prices)

    marked, upper_mass = [], parameters[6]
    for i in range(LANES):
        s = PARENT+i
        expected = old[s][5]-((-upper_mass*columns[0][i])//Q)
        if (selected[s]>>12)&15 != 3 or saved[s][5] != expected:
            raise ValueError(f"second group does not select this order-one ratio offer at {s}")
        marked.append(expected)
    columns.append(marked)
    output.mkdir(parents=True, exist_ok=True)
    raw = b"".join((z+2**72).to_bytes(20,"little") for col in columns for z in col)
    (output / "second-ratio.bin").write_bytes(raw)
    (output / "second-SHA256SUM").write_text(f"{sha256(raw).hexdigest()}  second-ratio.bin\n")
    print(f"{LANES} parent outputs and five ratio columns share the same {LANES} child addresses")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.first, args.second, args.output)


if __name__ == "__main__":
    main()
