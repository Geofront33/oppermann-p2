#!/usr/bin/env python3
"""Independently check directed SpacedSix frame updates without running Lean."""

import argparse
from array import array
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import sys

LENGTH = 34048
TOP = LENGTH - 1
Q = 2**43
LANES = 6
SPACING = 6
SEED_STAGE = 128
CAPACITY = 34
TRIM = 400
PITCH = 2 * TRIM
FINAL_STAGE = 2400
CANDIDATE_SHA256 = "adacd04c3b26f9b94453c191ea316ba4ab5ff33402fb469dacde5a189813133b"
SEED_SHA256 = "7ac14f5728c22ba22a18a8e22dead67ed2e04c50ae4cbc55a193862a216eb6ff"


def ceildiv(numerator, denominator):
    return -(-numerator // denominator)


def residual(address, lane):
    return 33537 - TRIM - address + PITCH * lane


def linear(coefficient, upper, negative):
    return coefficient * upper if coefficient >= 0 else -coefficient * negative


def decode(data, typecode, expected_width):
    result = array(typecode)
    if result.itemsize != expected_width:
        raise ValueError(f"Unsupported byte width for array({typecode!r})")
    result.frombytes(data)
    if sys.byteorder != "little":
        result.byteswap()
    return result


@dataclass
class Group:
    score: int
    size: int
    coefficients: list

    def term(self, value, order):
        lower, upper = self.coefficients[order]
        return ceildiv(value * (upper if value >= 0 else lower), Q)


def parse_groups(source):
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != CANDIDATE_SHA256:
        raise ValueError(f"Unexpected SHA-256 for group candidate source {source}")
    groups = []
    for index, line in enumerate(raw.splitlines()):
        score, size, degree, *words = map(int, line.split())
        live = min(size, TOP // score)
        # Some archived rows store coefficients beyond the physical update range.
        if len(words) != 2 * (degree + 1) or degree < live:
            raise ValueError(f"Invalid coefficient row {index + 1}")
        if index < 1152:
            expected_score = 1665 + index
        elif index < 1248:
            expected_score = 2816 + 4 * (index - 1151)
        else:
            expected_score = 3205 + 4 * (index - 1248)
        if score != expected_score or size < 0:
            raise ValueError(f"Invalid group layout at row {index + 1}")
        coefficients = list(zip(words[0::2], words[1::2]))[:live + 1]
        if coefficients[0] != (Q, Q):
            raise ValueError(f"Invalid constant coefficient at row {index + 1}")
        if index >= 1248:
            left = score - 5
            right = left + 4
            x = Fraction(4, left)
            cubic = x - x**2 / 2 + x**3 / 3
            quartic = cubic - x**4 / 4
            low_cut = 2 ** min(40, (left - 1) // 128)
            high_cut = 2 ** min(40, (right - 1) // 128)
            lower_mass = (Q * quartic).__floor__()
            if left != 3200:
                lower_mass -= ceildiv(Q, low_cut)
            upper_mass = (Q * cubic).__ceil__() + ceildiv(Q, high_cut)
            lower = upper = Q
            for order, (archived_lower, archived_upper) in enumerate(coefficients[1:], 1):
                free = max(0, lower_mass - ceildiv(Q * (order - 1), low_cut))
                lower = lower * free // (Q * order)
                upper = ceildiv(upper * upper_mass, Q * order)
                coefficients[order] = (max(lower, archived_lower), min(upper, archived_upper))
        if any(not 0 <= lower <= upper <= Q for lower, upper in coefficients):
            raise ValueError(f"Invalid directed coefficients at row {index + 1}")
        groups.append(Group(score, size, coefficients))
    if len(groups) != 2708:
        raise ValueError(f"Found {len(groups)} candidate groups, expected 2708")
    return groups


def read_manifest(source):
    manifest = {}
    prefix = "generated/spaced-inputs/spacing6/"
    for line in source.read_text(encoding="utf-8").splitlines():
        digest, name = line.split(maxsplit=1)
        if name.startswith(prefix):
            if len(digest) != 64 or name in manifest:
                raise ValueError(f"Invalid or duplicate checksum entry for {name}")
            manifest[name] = digest
    return manifest


def read_frozen(root, filename, manifest):
    data = (root / filename).read_bytes()
    key = f"generated/spaced-inputs/spacing6/{filename}"
    if sha256(data).hexdigest() != manifest.get(key):
        raise ValueError(f"Missing or incorrect checksum for {key}")
    return data


class Frame:
    def __init__(self, root, stage, manifest):
        self.stage = stage
        folder = "initial" if stage < 2 else "frames"
        raw = read_frozen(root, f"{folder}/{stage}.frame", manifest)
        if len(raw) != 76 * LENGTH:
            raise ValueError(f"Unexpected frame size at stage {stage}: {len(raw)}")
        if stage == 0 and sha256(raw).hexdigest() != SEED_SHA256:
            raise ValueError("Unexpected SHA-256 for the stage 0 frame")
        self.values = decode(raw[:64 * LENGTH], "q", 8)
        self.codes = decode(raw[64 * LENGTH:], "H", 2)
        self.upper = self.values[:LENGTH]
        self.negative = self.values[LENGTH:2 * LENGTH]
        if any(word < 0 for word in self.upper) or any(word > 0 for word in self.negative):
            raise ValueError(f"Unexpected sign of hard words at stage {stage}")
        if stage == 0:
            self.keep = None
        else:
            self.keep = read_frozen(root, f"{folder}/{stage}.kept", manifest)
            if len(self.keep) != LANES * LENGTH:
                raise ValueError(f"Unexpected retention-mask size at stage {stage}")
            if self.keep.count(0) + self.keep.count(1) != len(self.keep):
                raise ValueError(f"Nonbinary retention mask at stage {stage}")

    def fallback(self, seed, address, cap, target, up):
        pos = self.upper[address]
        neg = self.negative[address]
        if up:
            return cap * seed.upper[address] + linear(target - cap, pos, neg)
        return linear(-target, pos, neg)

    def mark(self, seed, cap, address, lane, up):
        if self.stage == 0:
            target = residual(address, lane)
            return linear(target if up else -target, self.upper[address], self.negative[address])
        offset = (2 * lane + (not up)) * LENGTH + address
        if not self.keep[offset]:
            return self.fallback(seed, address, cap, residual(address, lane), up)
        return self.values[2 * LENGTH + offset]


def hard_update(before, after, group):
    pos, neg = before.upper, before.negative
    span = group.score
    for address in range(LENGTH):
        positive = pos[address]
        negative = neg[address]
        best_upper = positive
        best_negative = negative if group.size == 0 else 0
        order_limit = min(group.size, (TOP - address) // span)
        for order in range(1, order_limit + 1):
            child = address + order * span
            pos_word, neg_word = (neg[child], pos[child]) if order % 2 else (pos[child], neg[child])
            positive += group.term(pos_word, order)
            negative += group.term(neg_word, order)
            if order % 2 == 0 or order == group.size:
                best_upper = min(best_upper, positive)
            if order % 2 or order == group.size:
                best_negative = min(best_negative, negative)
        if after.upper[address] != best_upper or after.negative[address] != best_negative:
            raise ValueError(
                f"Stage {after.stage}, hard address {address}: expected "
                f"{best_upper}, {best_negative}; found {after.upper[address]}, {after.negative[address]}"
            )


def read_quote(old, seed, level, cap, address, target, up, choice):
    if old.stage == 0:
        return linear(target if up else -target, old.upper[address], old.negative[address])
    anchor = min(TOP, SPACING * ceildiv(address, SPACING))
    live = min(3, anchor // level)
    if choice in (1, 2, 4):
        lane = choice.bit_length() - 1
        if lane < live:
            drift = target - residual(anchor, lane)
            return old.mark(seed, cap, anchor, lane, up) + linear(
                drift if up else -drift, old.upper[address], old.negative[address]
            )
    if anchor == address and choice in (3, 6):
        lane = 0 if choice == 3 else 1
        left = residual(address, lane)
        if lane + 1 < live and left <= target <= left + PITCH:
            delta = target - left
            first = old.mark(seed, cap, address, lane, up)
            last = old.mark(seed, cap, address, lane + 1, up)
            return ceildiv((PITCH - delta) * first + delta * last, PITCH)
    return old.fallback(seed, address, cap, target, up)


def offer_price(old, after, seed, group, previous_level, address, lane, up, code):
    score = group.score
    target = residual(address, lane)
    cap = score - PITCH
    previous_cap = max(0, previous_level - PITCH)
    depth = min(3, group.size, (TOP - address) // score)
    offer = code & 7

    def quote(order, target, sign):
        choice = (code >> (3 * order)) & 7
        return read_quote(old, seed, previous_level, previous_cap, address + order * score, target, sign, choice)

    if offer == 0:
        return after.fallback(seed, address, cap, target, up)
    if offer <= 4:
        cutoff = offer - 1
        gap = (cutoff + 1) * cap - target
        needs_debit = cutoff < group.size and gap > 0
        if cutoff > depth or up != (cutoff % 2 == 0) or (needs_debit and cutoff == depth):
            raise ValueError("Invalid parity, depth or debit address for inclusion offer")
        value = old.mark(seed, previous_cap, address, lane, up)
        for order in range(1, cutoff + 1):
            value += group.term(quote(order, target - order * cap, up != bool(order % 2)), order)
        if needs_debit:
            value += gap * group.term(old.upper[address + (cutoff + 1) * score], cutoff + 1)
        return value
    if offer == 5:
        if not up or target < cap or depth < 2:
            raise ValueError("Invalid sign, residual or depth for pair offer")
        first = target - cap
        second = 0
        if first:
            occupancy = min(CAPACITY, max(2, 2 * target // first))
            second = ceildiv(max(0, 2 * (occupancy * first - target)), occupancy * (occupancy - 1))
        return (old.mark(seed, previous_cap, address, lane, up)
                + group.term(quote(1, first, False), 1) + group.term(quote(2, second, True), 2))
    source = offer - 6
    if source >= lane:
        raise ValueError("Invalid source lane for same-stage affine offer")
    drift = PITCH * (lane - source)
    return after.mark(seed, cap, address, source, up) + linear(
        drift if up else -drift, after.upper[address], after.negative[address]
    )


def check_marks(old, after, seed, group, previous_level):
    count = 0
    for column in range(LANES):
        lane, sign = divmod(column, 2)
        up = sign == 0
        start = column * LENGTH
        offset = after.keep.find(1, start, start + LENGTH)
        while offset != -1:
            address = offset - start
            if address < (lane + 1) * group.score:
                raise ValueError(f"Stage {after.stage}, column {column}, address {address}: retained address is not live")
            if after.stage != 1 and address != TOP and address % SPACING:
                raise ValueError(f"Stage {after.stage}, column {column}, address {address}: off the retention lattice")
            code = after.codes[offset]
            try:
                price = offer_price(old, after, seed, group, previous_level, address, lane, up, code)
            except ValueError as error:
                raise ValueError(f"Stage {after.stage}, column {column}, address {address}, code {code}: {error}") from error
            frozen = after.values[2 * LENGTH + offset]
            if price > frozen:
                raise ValueError(
                    f"Stage {after.stage}, column {column}, address {address}, code {code}: "
                    f"computed {price} exceeds frozen upper bound {frozen}"
                )
            count += 1
            offset = after.keep.find(1, offset + 1, start + LENGTH)
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_root", type=Path, help="extracted generated/spaced-inputs/spacing6 directory")
    parser.add_argument("groups", type=Path, help="oppermann-five-verified-group-candidates.tsv")
    parser.add_argument(
        "--manifest", type=Path,
        help="trusted spaced-assets.sha256 (default: beside generated/ in the extracted Lean source)",
    )
    parser.add_argument("--from-stage", type=int, default=1)
    parser.add_argument("--through", type=int, default=FINAL_STAGE)
    args = parser.parse_args()
    if not 1 <= args.from_stage <= args.through <= FINAL_STAGE:
        parser.error(f"Require 1 <= --from-stage <= --through <= {FINAL_STAGE}")
    try:
        groups = parse_groups(args.groups)
        input_root = args.input_root.resolve()
        manifest = read_manifest(args.manifest or input_root.parents[2] / "spaced-assets.sha256")
        seed = Frame(input_root, 0, manifest)
        old = seed if args.from_stage == 1 else Frame(input_root, args.from_stage - 1, manifest)
        marked = 0
        for stage in range(args.from_stage, args.through + 1):
            index = SEED_STAGE + stage - 1
            group = groups[index]
            after = Frame(input_root, stage, manifest)
            hard_update(old, after, group)
            marked += check_marks(old, after, seed, group, groups[index - 1].score)
            old = after
            if stage % 100 == 0:
                print(f"Verified through stage {stage}; retained marks checked: {marked}", flush=True)
        hard_words = 2 * LENGTH * (args.through - args.from_stage + 1)
        print(f"Verified stages {args.from_stage}–{args.through}: {hard_words} hard words, {marked} retained marks.")
    except (OSError, ValueError) as error:
        parser.exit(1, f"Verification failed: {error}\n")


if __name__ == "__main__":
    main()
