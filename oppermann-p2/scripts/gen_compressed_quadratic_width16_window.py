#!/usr/bin/env python3
"""Archive the first grouped suffix, and its rounded upper child prices."""

import argparse
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack


TERMINAL = 34048
OFFSET = 31078
LANES = 34176 - OFFSET
ANCHOR_STOP = 34009


def signed(word):
    value = word // 2
    return -value if word % 2 else value


def generate(checkpoint, output):
    raw = (checkpoint / "checkpoint.bin").read_bytes()
    choices = (checkpoint / "offer-choices.bin").read_bytes()
    parameters = list(map(int, (checkpoint / "group.txt").read_text().split()))
    if len(raw) != 80 * TERMINAL or len(choices) != 4 * TERMINAL:
        raise ValueError("incorrect native checkpoint dimensions")
    if parameters[:3] != [1616, 61, 39]:
        raise ValueError("expected the first width-16 block")
    offers = [word for word, in iter_unpack("<I", choices)][OFFSET:]
    if any(word & 0xFFFF != 0x1111 for word in offers):
        raise ValueError("the four retained prices must all use the fallback on this window")

    rows = [list(map(signed, row)) for row in iter_unpack("<10Q", raw)][OFFSET:]
    if any(any(row[6:]) for row in rows):
        raise ValueError("expected two stored marked channels")
    columns = [[row[i] * (-1 if i == 1 else 1) for row in rows] for i in range(6)]
    for channel in range(2, 7):
        column = []
        for address, row in enumerate(rows, OFFSET):
            if address >= ANCHOR_STOP:
                column.append(0)
            else:
                anchor = ANCHOR_STOP - address
                target = anchor + 944 * (channel - 1)
                column.append(-((-target * row[4]) // anchor))
        columns.append(column)
    output.mkdir(parents=True, exist_ok=True)
    tape = output / "columns.bin"
    payload = b"".join(
        (word + (0 if i < 2 else 2**72)).to_bytes(20, "little")
        for i, col in enumerate(columns) for word in col + [0] * (LANES-len(col))
    )
    tape.write_bytes(payload)
    (output / "SHA256SUMS").write_text(f"{sha256(payload).hexdigest()}  columns.bin\n")
    print(f"{len(rows)} first-stage addresses, {ANCHOR_STOP-OFFSET} proportional lanes, five channels")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.checkpoint, args.output)


if __name__ == "__main__":
    main()
