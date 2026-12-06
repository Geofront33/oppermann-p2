#!/usr/bin/env python3
"""Check the exact integer scalar certificate. Standard library only."""

import argparse
import csv
import hashlib
import io
import re
import struct
from collections import Counter
from pathlib import Path


def ceiling(num, den):
    if num < 0 or den <= 0:
        raise ValueError((num, den))
    return (num + den - 1) // den


def load_budgets(path):
    data = path.read_bytes()
    source = data.decode()
    start = "def budgets : List Budget := ["
    end = "]\n\ntheorem coverage"
    body = source.split(start, 1)[1].split(end, 1)[0].strip()
    for entry in body.splitlines():
        match = re.fullmatch(r"\s*⟨(\d+),(\d+),(\d+),(\d+)⟩,?\s*", entry)
        if not match:
            raise ValueError(f"Unexpected budget input {entry!r}")
        yield tuple(map(int, match.groups()))


def recompute(lower, upper, base, marked):
    scale = 1 << 43
    rough_bits = 14
    y = upper - 400
    lam = 3 * y - 2 * upper
    cube_exponent = ceiling(2 * upper, 384)
    saving = min(50, (lower - 1) // 128 - cube_exponent)
    reciprocal_squares = ceiling(
        scale * (128 * rough_bits - (2 * upper - 2 * y) + 256),
        5 * (1 << rough_bits) * y,
    )
    endpoints = ceiling(2 * scale * lam, (1 << saving) * y)
    square = reciprocal_squares + endpoints
    gross = base * lam // y
    reserve = gross - marked - square
    if reserve <= 0:
        raise ValueError(f"Nonpositive reserve on [{lower},{upper}]: {reserve}")
    required_count_divisor = ceiling(2 * scale * lam, reserve * y)
    return dict(
        lo=lower, hi=upper, base=base, marked=marked, Y=y, lam=lam,
        cube_exponent=cube_exponent, saving=saving,
        reciprocal_squares=reciprocal_squares, endpoints=endpoints,
        square=square, gross=gross, reserve=reserve,
        required_count_divisor=required_count_divisor,
        scaled_slack=3421467 * reserve * y - 2 * scale * lam,
    )


def summarize(rows):
    if len(rows) != 632:
        raise ValueError(f"Expected 632 rows, got {len(rows)}")
    position = 4992
    for row in rows:
        if not (row["lo"] == position < row["hi"] <= position + 128):
            raise ValueError(f"Bad edge or width at {row}")
        if row["reserve"] < 5008573 or row["scaled_slack"] < 0:
            raise ValueError(f"Bad common count bound at {row}")
        position = row["hi"]
    if position != 31296:
        raise ValueError(f"Uncovered upper boundary {position}")
    for key in ("reserve", "scaled_slack", "required_count_divisor"):
        choose = max if key == "required_count_divisor" else min
        limit = choose(rows, key=lambda row: row[key])
        print(f'{key}={limit[key]} on [{limit["lo"]},{limit["hi"]}]')
    print("width counts =", dict(sorted(Counter(row["hi"] - row["lo"] for row in rows).items())))
    print("fee score slots =", sum(row["Y"] - 1792 for row in rows))


def check_seed(rows, frame):
    address_count = 34048
    if frame.stat().st_size != 76 * address_count:
        raise ValueError(f"Unexpected frame shape: {frame}")
    with frame.open("rb") as source:
        source.seek(8 * address_count)
        lower_signed = struct.unpack(f"<{address_count}q", source.read(8 * address_count))
    min_slack = None
    for row in rows:
        address = 33536 - (row["lo"] - 1)
        lower = max(-lower_signed[address], 0)
        slack = lower - row["base"]
        if slack < 0:
            raise ValueError(f"Broken seed receipt at {row['lo']}, address {address}")
        candidate = (slack, row["lo"], row["hi"])
        min_slack = candidate if min_slack is None else min(min_slack, candidate)
    print(f"PASS 632 seed readouts (minimum slack, lo, hi) = {min_slack}")


def check_funded(rows, directory):
    by_lower = {row["lo"]: row for row in rows}
    seen = set()
    min_slack = None
    packet_count = 0
    for path in sorted(directory.glob("PackedSharpFee*.lean")):
        if path.name.endswith("Data.lean"):
            continue
        pieces = re.split(r"(?m)^namespace PromotedCutoff\.EvenFee(\d+)\s*$", path.read_text())
        for lo_text, proof in zip(pieces[1::2], pieces[2::2]):
            lower = int(lo_text)
            row = by_lower[lower]
            if lower in seen:
                raise ValueError(f"Duplicate fee proof for {lower}")
            seen.add(lower)
            bank = re.search(r"(?s)private def amounts : Array ℕ := #\[(.*?)\]", proof)[1]
            amounts = [int(word) for word in bank.split(",") if word.strip()]
            summed = re.search(r"private theorem summed : .*?range (\d+),amount i\)=(\d+)", proof)
            tail = re.search(r"theorem tailBound : .*?bucket 3200 (\d+).*?≤ \((\d+):ℝ\)", proof)
            head = int(re.search(r"theorem head_eq : .*?\+middleWord fee=(\d+)", proof)[1])
            paid = re.search(r"theorem paidMass : .*?bucket 1792 (\d+).*?≤ \((\d+):ℝ\)", proof)
            expected_packets = ceiling(row["Y"] - 3200, 128)
            if len(amounts) != expected_packets or int(summed[1]) != expected_packets:
                raise ValueError(f"Wrong fee packet count at {lower}")
            if sum(amounts) != int(summed[2]):
                raise ValueError(f"Fee packet sum mismatch at {lower}")
            if int(tail[1]) != row["Y"] or int(paid[1]) != row["Y"]:
                raise ValueError(f"Fee cutoff mismatch at {lower}")
            tail_word = int(tail[2])
            if tail_word < ceiling(sum(amounts), 10**12) or int(paid[2]) != row["marked"]:
                raise ValueError(f"Invalid fee bound at {lower}")
            slack = row["marked"] - head - tail_word
            if slack < 0:
                raise ValueError(f"Fees exceed row budget at {lower}")
            candidate = (slack, lower, row["hi"])
            min_slack = candidate if min_slack is None else min(min_slack, candidate)
            packet_count += expected_packets
    if seen != by_lower.keys():
        raise ValueError(f"Missing fee proofs: {sorted(by_lower.keys() - seen)}")
    print(f"PASS {packet_count} literal fee packet totals across 632 rows")
    print(f"PASS fee budgets (minimum slack, lo, hi) = {min_slack}")


def digit(word, index, bits=160):
    return (word >> (bits * index)) & ((1 << bits) - 1)


def fee_reader(source):
    body = source.read_text()
    group = re.search(r"def prices : Prices := ⟨#\[(.*?)\], #\[(.*?)\]⟩", body, re.S)
    head, tail = ([int(value, 16) for value in re.findall(r"0x[0-9a-f]+", words)]
                  for words in group.groups())

    def fee(score):
        words, index = (head, score - 1792) if score < 3200 else (tail, score - 3200)
        page, lane = divmod(index, 128)
        return digit(words[page], lane)

    return fee


def check_examples(rows, project):
    generated = project / "generated/spaced"
    inputs = project / "generated/spaced-inputs"
    frames = inputs / "spacing6/frames"
    by_lower = {row["lo"]: row for row in rows}
    for lower, block in ((4992, 0), (6400, 1)):
        row = by_lower[lower]
        read_fee = fee_reader(generated / f"PackedSharpFee{lower}Data.lean")
        source = (generated / f"SpacedSixRowBlock{block}.lean").read_text()
        row_source = source.split(f"namespace PromotedCutoff.SpacedSixRow{lower}\n", 1)[1]
        row_source = row_source.split(f"end PromotedCutoff.SpacedSixRow{lower}", 1)[0]
        seed_chunks = re.search(r"(?s)private def seedChunks : List SeedChunk := \[(.*?)\n\]", row_source)[1]
        seed_frame = (frames / "0.frame").read_bytes()
        seen = set()
        min_slack = None
        for first, count, pieces in re.findall(r"⟨(\d+),(\d+),\[(.*?)\]⟩", seed_chunks):
            for offset, length in re.findall(r"\((\d+),(\d+)\)", pieces):
                if int(offset) + int(length) > int(count):
                    raise ValueError("Seed route overflows its window")
                for score in range(int(first) + int(offset), int(first) + int(offset) + int(length)):
                    x = 33536 - (lower - 1) + score + 1
                    upper = max(struct.unpack_from("<q", seed_frame, x * 8)[0], 0)
                    lower_word = max(-struct.unpack_from("<q", seed_frame, (34048 + x) * 8)[0], 0)
                    a = 33137 - x
                    span = row["hi"] - (lower - 1)
                    raw = span * upper + (a * upper if a >= 0 else a * lower_word)
                    slack = row["Y"] * read_fee(score) - raw
                    if slack < 0:
                        raise ValueError(f"Unpaid seed quote at [{lower},{row['hi']}], score {score}")
                    min_slack = slack if min_slack is None else min(min_slack, slack)
                    seen.add(score)
        if lower == 6400:
            code = int(re.search(r"(?m)^\s*⟨1,(0x[0-9a-f]+)⟩$", row_source)[1], 16)
            stage, group, slot, offset, count, start = [digit(code, i, 16) for i in range(6)]
            bits = code >> 96
            if stage != 2 or not (1794 <= start and 2 * 1794 + row["Y"] <= 2 * row["hi"]):
                raise ValueError("Unexpected non-seed route")
            bank_source = (generated / "SpacedQuotes1Data.lean").read_text()
            stage_source = bank_source.split(f"namespace Stage{stage}\n")[1].split(f"end Stage{stage}", 1)[0]
            group_source = stage_source.split(f"def Group{group}.profiles : List Profile := [", 1)[1].split("\n]", 1)[0]
            profile = re.findall(r"⟨(\d+),(\d+),(\d+),numerators\[(\d+)\]\?\.getD 0,\[(.*?)\]⟩", group_source)[slot]
            physical, length, span, quote_slot = map(int, profile[:4])
            if offset + count > length or span != row["hi"] - (lower - 1):
                raise ValueError("Unexpected non-seed profile bounds")
            pieces = [(int(first), int(size)) for first, size in re.findall(r"\((\d+),(\d+)\)", profile[4])]
            with (inputs / "physical-quotes/SpacedQuotes1.bin").open("rb") as bank:
                for index in range(quote_slot + 1):
                    fields = struct.unpack("<I", bank.read(4))[0]
                    if index < quote_slot:
                        bank.seek(12 * fields, io.SEEK_CUR)
                quotes = dict(struct.iter_unpack("<IQ", bank.read(12 * fields)))
            frame = (frames / "2.frame").read_bytes()
            kept = (frames / "2.kept").read_bytes()
            for j in range(count):
                if not (bits >> j) & 1:
                    continue
                score = start + 6 * j
                x = 33536 - (lower - 1) + score + 1
                anchor = min(34047, 6 * ceiling(x, 6))
                if physical + 6 * (offset + j) != x or kept[anchor] != 1:
                    raise ValueError(f"Unexpected address or demand mask for {score}")
                if not any(first <= offset + j < first + size for first, size in pieces):
                    raise ValueError(f"Missing non-seed quote profile slot for {score}")
                hard = max(struct.unpack_from("<q", frame, x * 8)[0], 0)
                mark = struct.unpack_from("<q", frame, (2 * 34048 + anchor) * 8)[0]
                raw = mark + (span + anchor - x) * hard
                quote = quotes[6 * (offset + j)]
                if not (raw <= quote <= row["Y"] * read_fee(score)):
                    raise ValueError(f"Unpaid non-seed quote at {score}")
                print(f"PASS stage 2, score {score}: {raw} <= {quote} <= {row['Y'] * read_fee(score)}")
                seen.add(score)
        if seen != set(range(1792, row["Y"])):
            raise ValueError(f"Incomplete score coverage at example {lower}")
        print(f"PASS all {len(seen)} quote slots on [{lower},{row['hi']}]")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("budgets", type=Path, help="generated/spaced/SpacedSixBudgets.lean")
    parser.add_argument("--output", type=Path, help="optional expanded CSV export")
    parser.add_argument("--seed-frame", type=Path, help="optionally check seed readouts from spacing6/frames/0.frame")
    parser.add_argument("--fee-proofs", type=Path, help="optionally check literal fee aggregates from generated/spaced")
    parser.add_argument("--examples", type=Path, help="optionally check the first and first non-seed rows from this project directory")
    args = parser.parse_args()
    rows = [recompute(*budget) for budget in load_budgets(args.budgets)]
    summarize(rows)
    if args.seed_frame:
        check_seed(rows, args.seed_frame)
    if args.fee_proofs:
        check_funded(rows, args.fee_proofs)
    if args.examples:
        check_examples(rows, args.examples)
    buffer = io.StringIO()
    writer = csv.DictWriter(buffer, list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    payload = buffer.getvalue().encode()
    print("source SHA-256 =", hashlib.sha256(args.budgets.read_bytes()).hexdigest())
    print("expanded CSV SHA-256 =", hashlib.sha256(payload).hexdigest())
    if args.output:
        args.output.write_bytes(payload)
    print("PASS literal scalar arithmetic")


if __name__ == "__main__":
    main()
