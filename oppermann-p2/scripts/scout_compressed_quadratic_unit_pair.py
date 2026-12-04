#!/usr/bin/env python3
"""Export a shared packed pair for the first live marked channel."""

import argparse
from pathlib import Path
from struct import pack, unpack

from scout_compressed_quadratic_unit_candidate import PHYSICAL_COUNT, Q, SCORE, WIDTH, digest


COEFF = (
    (Q, Q), (6055318670, 6055318671), (1561539, 1564502), (178, 180), (0, 1),
)
WEIGHT = 657


def rounded(z, degree):
    return -((-z*COEFF[degree][z>=0])//Q)


def linear(coefficient, pair):
    return coefficient*pair[coefficient<0]


def export(output, hard_bank, checkpoint):
    raw = unpack(f"<{2*PHYSICAL_COUNT}q", hard_bank.read_bytes())
    base = tuple(zip(raw[:PHYSICAL_COUNT], raw[PHYSICAL_COUNT:], strict=True))
    padded = base+((0, 0),)*(WIDTH-PHYSICAL_COUNT)
    next_hard = []
    for s in range(PHYSICAL_COUNT):
        p, n = base[s]
        best_p, best_n = p, 0
        current_p, current_n = p, -n
        for j in range(1, min(4, (PHYSICAL_COUNT-1-s)//SCORE)+1):
            u, v = base[s+j*SCORE]
            current_p += rounded(-v if j%2 else u, j)
            current_n += rounded(u if j%2 else -v, j)
            if j%2 == 0:
                best_p = min(best_p, current_p)
            if j%2 or j == 4:
                best_n = min(best_n, current_n)
        next_hard.append((best_p, -best_n))
    next_hard.extend([(0, 0)]*(WIDTH-PHYSICAL_COUNT))

    upper_seed = [[linear(((-1)**j)*(33065-s+944*j), padded[s]) for s in range(WIDTH)]
                  for j in range(5)]
    lower_seed = [[linear(((-1)**(j+1))*(33065-s+944*j), padded[s]) for s in range(WIDTH)]
                  for j in range(2)]

    def accumulated(seeds, degree):
        return [seeds[0][s]+sum(rounded(seeds[j][s+j*SCORE] if s+j*SCORE<WIDTH else 0, j)
                               for j in range(1, degree+1)) for s in range(WIDTH)]

    upper4 = accumulated(upper_seed, 4)
    upper2 = accumulated(upper_seed, 2)
    lower1 = accumulated(lower_seed, 1)
    correction1 = [rounded(p, 1) for p, _ in padded]
    upper0 = [upper_seed[0][s]+max(0, s-32408)*
              (correction1[s+SCORE] if s+SCORE<WIDTH else 0) for s in range(WIDTH)]
    fallback_upper = [WEIGHT*padded[s][0]+linear(33065-s-WEIGHT, next_hard[s]) for s in range(WIDTH)]
    fallback_lower = [linear(s-33065, next_hard[s]) for s in range(WIDTH)]
    lower3 = [linear(s-33065, padded[s])+sum(
        rounded(linear(((-1)**(j+1))*(33065-s-j*SCORE+944*j),
                       padded[s+j*SCORE] if s+j*SCORE<WIDTH else (0, 0)), j)
        for j in range(1, 4)) for s in range(WIDTH)]
    data = checkpoint.read_bytes()
    if len(data) != PHYSICAL_COUNT*80:
        raise ValueError("incorrect first-stage checkpoint size")

    def native(address, column):
        start = 80*address+8*column
        bits = int.from_bytes(data[start:start+8], "little")
        return -(bits//2) if bits%2 else bits//2

    for address, (positive, negative) in enumerate(next_hard[:PHYSICAL_COUNT]):
        if (positive, -negative) != (native(address, 0), native(address, 1)):
            raise ValueError(f"ordinary hard pair differs from the simplified native model at {address}")
    print(f"{PHYSICAL_COUNT} physical hard pairs match the simplified native model")
    special = [native(address, 2) for address in (29496, 29497)]
    upper = (upper4[:26281]+upper2[26281:29496]+special+fallback_upper[29498:32409]
             +upper0[32409:32447]+fallback_upper[32447:])
    lower = lower3[:27897]+lower1[27897:31098]+fallback_lower[31098:]
    for sign, words in enumerate((upper, lower)):
        diffs = []
        for address in range(SCORE, PHYSICAL_COUNT):
            diffs.append((words[address]-native(address, 2+sign), address))
        minimum = min(diffs)
        if minimum[0] < 0:
            raise ValueError(f"unexpected tighter quote from conservative route at {minimum[1]}")
        loss, where = max(diffs)
        print(f"sign {sign}: {len(diffs)} live words, {sum(delta!=0 for delta, _ in diffs)} repriced, maximum increase {loss} at {where}")
    output.mkdir(parents=True, exist_ok=True)
    file = output / "unit-mark0-pair.bin"
    pairs = [column for column in zip(*next_hard, strict=True)]
    columns = [*pairs, correction1, *upper_seed, upper4, upper2, lower1, upper0,
               fallback_upper, fallback_lower, upper, lower]
    file.write_bytes(b"".join(pack(f"<{WIDTH}q", *column) for column in columns))
    (output / "SHA256SUMS").write_text(digest(file))
    print(f"special upper prices: {special[0]} at 29496 and {special[1]} at 29497")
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
