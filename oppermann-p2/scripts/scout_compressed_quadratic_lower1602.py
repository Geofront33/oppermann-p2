#!/usr/bin/env python3
"""Export the stage-1602 channel-zero lower route from the simplified checkpoint."""

import argparse
from pathlib import Path
from struct import pack

from scout_compressed_quadratic_stage_routes import ceildiv, group, unpack_checkpoint
from scout_compressed_quadratic_unit_candidate import PHYSICAL_COUNT, Q, WIDTH, digest


def export(output, previous, latest):
    score, size, _, coefficients = group(latest)
    if (score, size)!=(1602, 5):
        raise ValueError("the reference second-stage group must have score 1602 and size five")
    old = unpack_checkpoint(previous / "checkpoint.bin")
    current = unpack_checkpoint(latest / "checkpoint.bin")
    old += [(0,)*10]*(WIDTH-PHYSICAL_COUNT)
    current += [(0,)*10]*(WIDTH-PHYSICAL_COUNT)
    hard_positive = [row[0] for row in current]
    hard_negative = [-row[1] for row in current]

    def term(s, j):
        index = s+j*score
        value = old[index][2+2*j+(not j%2)] if index<WIDTH else 0
        return ceildiv(value*coefficients[j][value>=0], Q)

    lower3 = [0 if s<score else old[s][3]+sum(term(s,j) for j in range(1,4)) for s in range(WIDTH)]
    lower1 = [0 if s<score else old[s][3]+term(s,1) for s in range(WIDTH)]
    fallback = [0 if s<score else (s-33065)*(p if s>=33065 else n)
                for s,(p,n) in enumerate(zip(hard_positive,hard_negative,strict=True))]
    final = lower3[:27893]+lower1[27893:31096]+fallback[31096:]
    for s in range(score, PHYSICAL_COUNT):
        if final[s]!=current[s][3]:
            raise ValueError(f"native lower candidate changed at address {s}")
    file = output / "unit-lower1602.bin"
    output.mkdir(parents=True, exist_ok=True)
    file.write_bytes(b"".join(pack(f"<{WIDTH}q", *column) for column in
                              (hard_positive,hard_negative,lower3,lower1,fallback,final)))
    (output / "SHA256SUMS").write_text(digest(file))
    print(f"confirmed {PHYSICAL_COUNT-score} live lower words at score {score}")
    print(digest(file), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("previous", type=Path)
    parser.add_argument("latest", type=Path)
    args = parser.parse_args()
    export(args.output,args.previous,args.latest)


if __name__ == "__main__":
    main()
