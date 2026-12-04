#!/usr/bin/env python3
"""Export the common packed routes for channels one, two and three at stage 1601."""

import argparse
from pathlib import Path
from struct import pack, unpack

from scout_compressed_quadratic_unit_candidate import PHYSICAL_COUNT, SCORE, WIDTH, digest
from scout_compressed_quadratic_unit_pair import WEIGHT, linear, rounded


EXTRA_SEEDS = ((4, False), (5, True), (5, False), (6, True), (6, False), (7, True))


def export(output, hard_bank, checkpoint):
    raw = unpack(f"<{2*PHYSICAL_COUNT}q", hard_bank.read_bytes())
    base = tuple(zip(raw[:PHYSICAL_COUNT], raw[PHYSICAL_COUNT:], strict=True))
    base += ((0, 0),)*(WIDTH-PHYSICAL_COUNT)
    native = checkpoint.read_bytes()
    if len(native) != 80*PHYSICAL_COUNT:
        raise ValueError("incorrect simplified checkpoint length")

    def word(address, column):
        start = 80*address+8*column
        bits = int.from_bytes(native[start:start+8], "little")
        return -(bits//2) if bits%2 else bits//2

    hard = tuple((word(address, 0), -word(address, 1)) for address in range(PHYSICAL_COUNT))
    hard += ((0, 0),)*(WIDTH-PHYSICAL_COUNT)

    def seed(s, m, up):
        return linear((1 if up else -1)*(33065-s+944*m), base[s] if s<WIDTH else (0, 0))

    def accumulated(s, m, up, degree):
        return seed(s, m, up)+sum(rounded(seed(s+j*SCORE, m+j, up != bool(j%2)), j)
                                  for j in range(1, degree+1))

    columns = [[seed(s, m, up) for s in range(WIDTH)] for m, up in EXTRA_SEEDS]
    for m in range(1, 4):
        u4 = [accumulated(s, m, True, 4) for s in range(WIDTH)]
        u2 = [accumulated(s, m, True, 2) for s in range(WIDTH)]
        l3 = [accumulated(s, m, False, 3) for s in range(WIDTH)]
        l1 = [accumulated(s, m, False, 1) for s in range(WIDTH)]
        fallback_upper = [WEIGHT*base[s][0]+linear(33065-s+944*m-WEIGHT, hard[s]) for s in range(WIDTH)]
        fallback_lower = [linear(s-33065-944*m, hard[s]) for s in range(WIDTH)]
        first = word(29496, 2+2*m)
        second = word(29497, 2+2*m)
        neighbor = word(31097, 3+2*(m-1))+linear(-944, hard[31097])
        upper = u4[:26280]+u2[26280:29496]+[first, second]+fallback_upper[29498:]
        lower = l3[:27897]+l1[27897:31097]+[neighbor]+fallback_lower[31098:]
        for sign, values in enumerate((upper, lower)):
            for s in range((m+1)*SCORE, PHYSICAL_COUNT):
                if values[s] != word(s, 2+2*m+sign):
                    raise ValueError(f"route differs at channel {m}, sign {sign}, address {s}")
        print(f"channel {m}, {PHYSICAL_COUNT-(m+1)*SCORE} live entries per sign, exact")
        print(f"quadratic {first}, occupied {second}, neighbor {neighbor}")
        columns.extend((u4, u2, l3, l1, fallback_upper, fallback_lower, upper, lower))
    output.mkdir(parents=True, exist_ok=True)
    file = output / "unit-mark-higher.bin"
    file.write_bytes(b"".join(pack(f"<{WIDTH}q", *column) for column in columns))
    (output / "SHA256SUMS").write_text(digest(file))
    print(digest(file), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("hard_bank", type=Path)
    parser.add_argument("checkpoint", type=Path)
    args = parser.parse_args()
    export(args.output, args.hard_bank, args.checkpoint)


if __name__ == "__main__":
    main()
