#!/usr/bin/env python3
"""Export the unit-spaced, order-three lower candidate of the first marked stage."""

import argparse
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack


WIDTH = 34176
PHYSICAL_COUNT = 34048
SCORE = 1601
Q = 1 << 43


def digest(path):
    return f"{sha256(path.read_bytes()).hexdigest()}  {path.name}\n"


def export(output, hard_bank, native_state, native_choices):
    hard = unpack(f"<{2*PHYSICAL_COUNT}q", hard_bank.read_bytes())
    state = native_state.read_bytes()
    codes = unpack(f"<{PHYSICAL_COUNT}I", native_choices.read_bytes())
    if len(state) != 80*PHYSICAL_COUNT:
        raise ValueError("incorrect native checkpoint size")
    coefficients = ((6055318670, 6055318671), (1561539, 1564502), (178, 180))

    def seed(address, channel):
        if address >= PHYSICAL_COUNT:
            return 0
        coefficient = ((-1)**(channel+1))*(33065-address+944*channel)
        return coefficient*hard[address+PHYSICAL_COUNT*(coefficient<0)]

    def scaled(value, enclosure):
        return -((-value*enclosure[value>=0])//Q)

    words = [[seed(address, j) for address in range(WIDTH)] for j in range(4)]
    quote = []
    for address in range(WIDTH):
        result = words[0][address]
        for j, interval in enumerate(coefficients, 1):
            result += scaled(seed(address+j*SCORE, j), interval)
        quote.append(result)

    last = PHYSICAL_COUNT-1-3*SCORE
    exact = selected = 0
    for address in range(SCORE, last+1):
        word = int.from_bytes(state[80*address+24:80*address+32], "little")
        saved = -(word//2) if word%2 else word//2
        exact += quote[address]==saved
        if (codes[address]>>4)%16==5:
            selected += 1
            if quote[address]!=saved:
                raise ValueError(f"native choice 5 differs at {address}")

    output.mkdir(parents=True, exist_ok=True)
    file = output / "unit-first-candidate.bin"
    file.write_bytes(b"".join(pack(f"<{WIDTH}q", *column) for column in [*words, quote]))
    (output / "SHA256SUMS").write_text(digest(file))
    print(f"{WIDTH} packed entries, legal addresses {SCORE} through {last}")
    print(f"{selected} native choice-5 records and {exact} exact saved matches over {last-SCORE+1} legal slots")
    print(digest(file), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("hard_bank", type=Path)
    parser.add_argument("first_stage", type=Path)
    args = parser.parse_args()
    export(args.output, args.hard_bank, args.first_stage / "checkpoint.bin", args.first_stage / "offer-choices.bin")


if __name__ == "__main__":
    main()
