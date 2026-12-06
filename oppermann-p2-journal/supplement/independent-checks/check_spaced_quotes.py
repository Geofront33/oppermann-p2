#!/usr/bin/env python3
"""Numerically verify SpacedSix quotes against the frozen release, without Lean.

Usage: python3 check_spaced_quotes.py PATH_TO_OPPERMANN_P2 [--row L ...]
With no --row, check every released row. A row selector is its lower score.
The state recurrence and the prime estimates underlying the fees are inputs.
"""

import argparse
from bisect import bisect_right
from collections import OrderedDict
from contextlib import ExitStack
from dataclasses import dataclass
from functools import lru_cache
import mmap
from pathlib import Path
import re
import struct
import sys


SCORE_START = 1792
ADDR_ORIGIN = 33536
ADDRESS_COUNT = 34048
LAST_STAGE = 2400
SPACING = 6
BITS = 160
RADIX_MASK = (1 << BITS) - 1
PAIR = re.compile(r"\((\d+),\s*(\d+)\)")
HEX = re.compile(r"0x[0-9a-f]+", re.I)
PACK = re.compile(r"⟨(\d+),(0x[0-9a-f]+)⟩", re.I)
ROW = re.compile(r"^namespace PromotedCutoff\.SpacedSixRow(\d+)\s*$", re.M)
STAGE = re.compile(r"^namespace Stage(\d+)\s*$", re.M)
PROFILE_GROUP = re.compile(r"^def Group(\d+)\.profiles : List Profile := \[\n(.*?)^\]", re.M | re.S)
PROFILE = re.compile(
    r'⟨(\d+),(\d+),(\d+),'
    r'(?:numerators\[(\d+)\]\?\.getD 0|numerators (\d+)|spacedQuoteWord% "([^"]+)" (\d+))'
    r',\[(.*?)\]⟩'
)
FUNDED = re.compile(
    r"^private def page\d+ : FundedPage := ⟨(\d+),(\d+),(0x[0-9a-f]+),\[\n(.*?)^\]⟩",
    re.M | re.S,
)
RAW = re.compile(
    r"^def raw(\d+) : RawReceiptPage :=\s+⟨⟨(\d+),(\d+),(0x[0-9a-f]+),(0x[0-9a-f]+)⟩,\[\n(.*?)^\s*\]⟩",
    re.M | re.S,
)
SHARED = re.compile(r"^private def shared(\d+) : SharedPayment := ⟨(\d+),(\d+),\[(.*?)\]⟩", re.M)
SHARED_LINK = re.compile(
    r"^private theorem sharedPaid(\d+) : shared\1\.check "
    r"(?:PromotedCutoff\.SpacedSixRow(\d+)\.)?budget budget prices "
    r"(?:PromotedCutoff\.SpacedSixRow(\d+)\.)?raw(\d+)\.window=true :=",
    re.M,
)
SEED = re.compile(r"^private def seedChunks : List SeedChunk := \[\n(.*?)^\]", re.M | re.S)
SEED_CHUNK = re.compile(r"⟨(\d+),(\d+),\[(.*?)\]⟩")
BUDGET = re.compile(r"⟨(\d+),(\d+),(\d+),(\d+)⟩")
I64 = struct.Struct("<q")
U32 = struct.Struct("<I")
FIELD = struct.Struct("<IQ")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digit(word, index):
    return (word >> (BITS * index)) & RADIX_MASK


def positions(text, count):
    for start, length in PAIR.findall(text):
        start, length = int(start), int(length)
        require(length > 0 and start + length <= count, "Invalid selected piece")
        yield from range(start, start + length)


def set_bits(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def stage_level(stage):
    if stage == 0:
        return 0
    index = 128 + stage
    if index <= 1152:
        return 1664 + index
    if index <= 1248:
        return 2816 + 4 * (index - 1152)
    nominal = 3200 + 4 * (index - 1248)
    return nominal + (nominal + 11999) // 12000


@dataclass(frozen=True)
class Budget:
    lo: int
    hi: int
    base: int
    debit: int

    @property
    def height(self):
        return self.hi - 400

    @property
    def span(self):
        return self.hi - self.lo + 1

    def address(self, score):
        return ADDR_ORIGIN - (self.lo - 1) + score + 1

    def __str__(self):
        return f"[{self.lo},{self.hi}]"


@dataclass(frozen=True)
class Profile:
    start: int
    count: int
    span: int
    archive_offset: int
    selected: frozenset


@dataclass
class RawPage:
    first: int
    size: int
    numerators: int
    mask: int
    witnesses: dict


class MappedInputs:
    """Keep recent frames mapped, without loading whole frame columns."""

    def __init__(self, directory, open_limit):
        self.directory = directory
        self.open_limit = open_limit
        self.frames = OrderedDict()

    def close(self):
        for resources, _, _ in self.frames.values():
            resources.close()
        self.frames.clear()

    def get(self, stage):
        if stage not in self.frames:
            with ExitStack() as resources:
                directory = self.directory.with_name("initial") if stage == 1 else self.directory
                with (directory / f"{stage}.frame").open("rb") as source:
                    frame = resources.enter_context(mmap.mmap(source.fileno(), 0, access=mmap.ACCESS_READ))
                require(len(frame) == 76 * ADDRESS_COUNT, f"Stage {stage}: invalid frame length")
                flags = None
                if stage != 0:
                    with (directory / f"{stage}.kept").open("rb") as source:
                        flags = resources.enter_context(mmap.mmap(source.fileno(), 0, access=mmap.ACCESS_READ))
                    require(len(flags) == 6 * ADDRESS_COUNT, f"Stage {stage}: invalid demand-mask length")
                self.frames[stage] = (resources.pop_all(), frame, flags)
            if len(self.frames) > self.open_limit:
                _, (old, _, _) = self.frames.popitem(last=False)
                old.close()
        self.frames.move_to_end(stage)
        _, frame, flags = self.frames[stage]
        return frame, flags


class Verifier:
    def __init__(self, project, frame_limit):
        self.source = project / "generated/spaced"
        self.inputs = project / "generated/spaced-inputs"
        self.frames = MappedInputs(self.inputs / "spacing6/frames", frame_limit)
        table = (self.source / "SpacedSixBudgets.lean").read_text()
        self.budgets = [Budget(*map(int, fields)) for fields in BUDGET.findall(table)]
        require(len(self.budgets) == 632, "Expected 632 budget rows")
        current = 4992
        for budget in self.budgets:
            require(budget.lo == current < budget.hi <= current + 128, f"Bad cover at {budget}")
            current = budget.hi
        require(current == 31296, "Incomplete cover")
        self.by_score = {b.lo: (i, b) for i, b in enumerate(self.budgets)}
        self.fee_bundles = sorted(
            int(path.name.removeprefix("PackedSharpFeeBundle").removesuffix("Data.lean"))
            for path in self.source.glob("PackedSharpFeeBundle*Data.lean")
        )

    @lru_cache(maxsize=1)
    def row_block(self, block):
        source = (self.source / f"SpacedSixRowBlock{block}.lean").read_text()
        pieces = ROW.split(source)
        return {int(lo): tail.split(f"end PromotedCutoff.SpacedSixRow{lo}", 1)[0]
                for lo, tail in zip(pieces[1::2], pieces[2::2])}

    def row(self, budget):
        index, _ = self.by_score[budget.lo]
        source = self.row_block(index // 16)[budget.lo]
        words = BUDGET.findall(source)
        require(len(words) == 1 and Budget(*map(int, words[0])) == budget,
                f"Budget readout mismatch at {budget}")
        return source

    @lru_cache(maxsize=1)
    def fee_source(self, name):
        return (self.source / name).read_text()

    def fees(self, budget):
        name = f"PackedSharpFee{budget.lo}Data.lean"
        if not (self.source / name).is_file():
            previous = bisect_right(self.fee_bundles, budget.lo) - 1
            require(previous >= 0, f"No fee data for {budget}")
            name = f"PackedSharpFeeBundle{self.fee_bundles[previous]}Data.lean"
        text = self.fee_source(name)
        namespace = f"PromotedCutoff.EvenFee{budget.lo}"
        _, found, body = text.partition(f"namespace {namespace}\n")
        require(found, f"Fee namespace for {budget} absent from {name}")
        body = body.split(f"end {namespace}", 1)[0]
        match = re.search(r"def prices : Prices := ⟨#\[(.*?)\], #\[(.*?)\]⟩", body, re.S)
        require(match is not None, f"Unrecognized fee table for {budget}")
        require(re.search(rf"def fee := prices\.fee {budget.height}\b", body), f"Fee cutoff differs for {budget}")
        fees = []
        for array, size in zip(match.groups(), (3200 - SCORE_START, budget.height - 3200)):
            pages = HEX.findall(array)
            require(len(pages) == (size + 127) // 128, f"Incorrect fee page count for {budget}")
            for page_index, page in enumerate(pages):
                count = min(128, size - 128 * page_index)
                raw = int(page, 16).to_bytes(20 * 129, "little")
                fees.extend(int.from_bytes(raw[i:i+20], "little") for i in range(0, 20 * count, 20))
        return fees

    @lru_cache(maxsize=48)
    def quote_bank(self, first):
        stem = f"SpacedQuotes{first}"
        body = (self.source / f"{stem}Data.lean").read_text()
        raw = (self.inputs / "physical-quotes" / f"{stem}.bin").read_bytes()
        archive_name = f"{stem}.bin"
        for name in re.findall(r'spacedQuote(?:Words|Lookup)% "([^"]+)"', body):
            require(Path(name).name == archive_name, f"Wrong quote archive for {stem}")
        pieces = STAGE.split(body)
        groups = {}
        indices = []
        for name, source in zip(pieces[1::2], pieces[2::2]):
            stage = int(name)
            require(first <= stage < first + 8, f"Stage outside quote bank {stem}")
            for group, profiles in PROFILE_GROUP.findall(source):
                result = []
                matches = list(PROFILE.finditer(profiles))
                remaining = PROFILE.sub("", profiles).replace(",", "").strip()
                require(not remaining, f"Unsupported profile metadata in {stem}, stage {stage}")
                for match in matches:
                    start, count, span = map(int, match.groups()[:3])
                    index, lookup, archive, offset, selected = match.groups()[3:]
                    if offset is not None:
                        require(Path(archive).name == archive_name, f"Wrong quote archive for {stem}")
                        archive_offset = int(offset)
                    else:
                        target = int(index if index is not None else lookup)
                        while len(indices) <= target:
                            next_offset = indices[-1][1] if indices else 0
                            _, end = self.profile_extent(raw, next_offset)
                            indices.append((next_offset, end))
                        archive_offset = indices[target][0]
                    result.append(Profile(start, count, span, archive_offset,
                                          frozenset(positions(selected, count))))
                groups[stage, int(group)] = result
        return raw, groups

    @staticmethod
    def profile_extent(raw, offset):
        require(0 <= offset <= len(raw) - 4, "Quote profile lacks its header")
        size = U32.unpack_from(raw, offset)[0]
        stop = offset + 4 + size * FIELD.size
        require(0 < size <= ADDRESS_COUNT and stop <= len(raw), "Quote profile is truncated")
        return size, stop

    @lru_cache(maxsize=8192)
    def quote_profile(self, stage, group, slot):
        first = 1 + 8 * ((stage - 1) // 8)
        raw, groups = self.quote_bank(first)
        profile = groups[stage, group][slot]
        _, stop = self.profile_extent(raw, profile.archive_offset)
        quotes = {}
        previous = -1
        for offset, value in FIELD.iter_unpack(raw[profile.archive_offset + 4:stop]):
            require(previous < offset < ADDRESS_COUNT, f"Bad quote offsets at stage {stage}")
            quotes[offset] = value
            previous = offset
        require(quotes.keys() == {SPACING * i for i in profile.selected},
                f"Profile shape does not match its archived offsets at stage {stage}")
        return profile, quotes

    def routed(self, budget, packs):
        entries = PACK.findall(packs)
        require(not PACK.sub("", packs).replace(",", "").strip(), f"Unsupported route page at {budget}")
        for count_text, word_text in entries:
            count, word = int(count_text), int(word_text, 16)
            require(0 < count <= 64 and word >> (128 * count) == 0, f"Malformed route word at {budget}")
            for i in range(count):
                code = (word >> (128 * i)) & ((1 << 128) - 1)
                stage, group, slot, offset, width, first = [(code >> (16 * j)) & 65535 for j in range(6)]
                selected = code >> 96
                require(0 < width <= 32 and selected and selected >> width == 0,
                        f"Bad route selection at {budget}, starting score {first}")
                require(0 < stage <= LAST_STAGE and SCORE_START <= first and
                        first + SPACING * (width - 1) < budget.height, f"Ineligible route at {budget}")
                level = stage_level(stage)
                require(level <= first and 2 * level + budget.height <= 2 * budget.hi,
                        f"Stage {stage} is ineligible at {budget}, score {first}")
                profile, quotes = self.quote_profile(stage, group, slot)
                require(profile.span == budget.span and offset + width <= profile.count and
                        profile.start + SPACING * offset == budget.address(first),
                        f"Profile address or window mismatch at {budget}, score {first}")
                frame, flags = self.frames.get(stage)
                for j in set_bits(selected):
                    score = first + SPACING * j
                    point = offset + j
                    address = profile.start + SPACING * point
                    anchor = min(ADDRESS_COUNT - 1, SPACING * ((address + SPACING - 1) // SPACING))
                    if not (0 <= address <= anchor and point in profile.selected and flags[anchor] == 1):
                        raise ValueError(f"Quote address or demand missing at {budget}, stage {stage}, score {score}")
                    mark = I64.unpack_from(frame, 8 * (2 * ADDRESS_COUNT + anchor))[0]
                    hard = max(0, I64.unpack_from(frame, 8 * address)[0])
                    raw = mark + (budget.span + anchor - address) * hard
                    quote = quotes[SPACING * point]
                    if raw > quote:
                        raise ValueError(f"Archive understates stage {stage} at {budget}, score {score}")
                    yield score, stage, first, first + SPACING * (width - 1), quote

    @lru_cache(maxsize=6)
    def raw_pages(self, lo):
        _, budget = self.by_score[lo]
        source = self.row(budget)
        pages = {}
        entries = RAW.findall(source)
        require(source.count(": RawReceiptPage :=") == len(entries), f"Unparsed raw receipt at {budget}")
        for name, first, size, nums, bits, routes in entries:
            first, size, nums, bits = int(first), int(size), int(nums, 16), int(bits, 16)
            require(int(name) == first and first not in pages and 0 < size <= 128 and
                    SCORE_START <= first and first + size <= budget.height and
                    bits >> size == 0 and nums >> (BITS * size) == 0,
                    f"Invalid raw receipt {name} at {budget}")
            witnesses = {}
            for score, stage, _, _, quote in self.routed(budget, routes):
                index = score - first
                if not (0 <= index < size and quote <= digit(nums, index)):
                    raise ValueError(f"Archive is outside the anchor cap at {budget}, score {score}")
                witnesses[score] = stage
            require(all(first + index in witnesses for index in set_bits(bits)),
                    f"Uncovered raw receipt mask at {budget}, score {first}")
            pages[first] = RawPage(first, size, nums, bits, witnesses)
        return pages

    def fee_window(self, budget, first, size):
        boundary = SCORE_START if first < 3200 else 3200
        require(0 < size and SCORE_START <= first and first + size <= budget.height and
                (first - boundary) % 128 + size <= 128 and
                (first >= 3200 or first + size <= 3200),
                f"Invalid fee window at {budget}, score {first}")

    def verify(self, budget):
        text = self.row(budget)
        fees = self.fees(budget)
        seen = bytearray(len(fees))
        seed_count = 0
        seed_frame, _ = self.frames.get(0)
        seed = SEED.search(text)
        require(seed is not None, f"Missing seed routes for {budget}")
        for first, size, pieces in SEED_CHUNK.findall(seed[1]):
            first, size = int(first), int(size)
            self.fee_window(budget, first, size)
            for offset in positions(pieces, size):
                score = first + offset
                address = budget.address(score)
                require(0 <= address < ADDRESS_COUNT, f"Seed address out of range at {budget}")
                u = max(0, I64.unpack_from(seed_frame, 8 * address)[0])
                l = max(0, -I64.unpack_from(seed_frame, 8 * (ADDRESS_COUNT + address))[0])
                residual = 33137 - address
                raw = budget.span * u + residual * (u if residual >= 0 else l)
                index = score - SCORE_START
                if raw > budget.height * fees[index]:
                    raise ValueError(f"Unpaid seed score {score} at {budget}")
                seen[index] = 1
                seed_count += 1

        direct_count = 0
        pages = FUNDED.findall(text)
        require(text.count(": FundedPage :=") == len(pages), f"Unparsed funded page at {budget}")
        for first, size, price, routes in pages:
            first, size, price = int(first), int(size), int(price, 16)
            self.fee_window(budget, first, size)
            require(price >> (BITS * size) == 0 and
                    all(digit(price, index) == fees[first + index - SCORE_START] for index in range(size)),
                    f"Funded fee literals disagree at {budget}, score {first}")
            for score, _, start, end, quote in self.routed(budget, routes):
                index = score - SCORE_START
                if not (first <= start <= score <= end < first + size and quote <= budget.height * fees[index]):
                    raise ValueError(f"Unpaid direct score {score} at {budget}")
                seen[index] = 1
                direct_count += 1

        shared_count = 0
        links = {int(i): (int(lo or budget.lo), int(owner or budget.lo), int(first))
                 for i, lo, owner, first in SHARED_LINK.findall(text)}
        payments = SHARED.findall(text)
        require(len(payments) == len(links) == text.count(": SharedPayment :="),
                f"Unparsed or unlinked shared page at {budget}")
        for name, offset, count, pieces in payments:
            origin, owner, first = links[int(name)]
            offset, count = int(offset), int(count)
            _, anchor = self.by_score[origin]
            require(origin == owner and 0 < anchor.lo <= budget.lo and anchor.hi <= budget.hi and
                    anchor.span == budget.span, f"Illegal anchor {anchor} for {budget}")
            page = self.raw_pages(origin)[first]
            delta = budget.lo - anchor.lo
            self.fee_window(budget, page.first + offset + delta, count)
            require(offset + count <= page.size, f"Shared cap offset too wide at {budget}")
            for point in positions(pieces, count):
                anchor_index = offset + point
                score_before = page.first + anchor_index
                score = score_before + delta
                if not (page.mask >> anchor_index) & 1:
                    raise ValueError(f"Shared mask misses {score} at {budget}")
                stage = page.witnesses[score_before]
                level = stage_level(stage)
                if not (level <= score and 2 * level + budget.height <= 2 * budget.hi and
                        anchor.address(score_before) == budget.address(score)):
                    raise ValueError(f"Shared address or eligibility failed at {budget}, score {score}")
                index = score - SCORE_START
                if digit(page.numerators, anchor_index) > budget.height * fees[index]:
                    raise ValueError(f"Unpaid shared score {score} at {budget}")
                seen[index] = 1
                shared_count += 1
        if 0 in seen:
            raise ValueError(f"{budget}: missing quote for score {SCORE_START + seen.index(0)}")
        return len(seen), seed_count, direct_count, shared_count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="release package's oppermann-p2 directory")
    parser.add_argument("--row", type=int, action="append", help="check this lower score (repeatable)")
    parser.add_argument("--max-open-frames", type=int, default=64)
    parser.add_argument("--verbose", action="store_true", help="print the route counts for every checked row")
    args = parser.parse_args()
    if args.max_open_frames < 1:
        parser.error("--max-open-frames must be positive")
    project = args.project
    if not (project / "generated/spaced").is_dir() and (project / "oppermann-p2").is_dir():
        project = project / "oppermann-p2"
    verifier = Verifier(project, args.max_open_frames)
    try:
        scores = set(args.row or ())
        unknown = scores - verifier.by_score.keys()
        if unknown:
            parser.error(f"unknown row lower scores: {sorted(unknown)}")
        rows = [budget for budget in verifier.budgets if not scores or budget.lo in scores]
        covered = 0
        for budget in rows:
            slots, seed, direct, shared = verifier.verify(budget)
            covered += slots
            if args.verbose or scores:
                print(f"{budget} PASS {slots} scores ({seed} seed, {direct} direct, {shared} shared)", flush=True)
        require(scores or covered == 14946736, "Wrong total number of score slots")
        print(f"PASS {covered:,} score obligations in {len(rows)} rows")
    finally:
        verifier.frames.close()


if __name__ == "__main__":
    try:
        main()
    except (IndexError, KeyError, OSError, ValueError) as error:
        sys.exit(f"FAIL: {error}")
