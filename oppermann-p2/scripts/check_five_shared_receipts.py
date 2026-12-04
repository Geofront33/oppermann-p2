#!/usr/bin/env python3
"""Check and group the archived five-column receipts by stage, width and address."""

import argparse
from collections import Counter
import json
from pathlib import Path
import struct

from gen_five_receipt_arithmetic import band


PROJECT = Path(__file__).resolve().parents[1]
ARCHIVE = PROJECT / "data/handoff-2026-12-03/five"
FIRST_SCORE = 1664
LAST_STAGE = 2428
KEY_BITS = 17
ADDRESS_MASK = (1 << 16) - 1
CEILING = struct.Struct("<BHQ")
TAIL_START = {4: 13138, 16: 15474}


def offer_key(stage, width, address):
    return (stage << KEY_BITS) | ((width == 16) << 16) | address


def split_key(key):
    return key >> KEY_BITS, 16 if key & (1 << 16) else 4, key & ADDRESS_MASK


def read_limits():
    limits = {}
    prefix = {}
    records = 0
    for stage in range(LAST_STAGE + 1):
        for width, address, bound in CEILING.iter_unpack((ARCHIVE / "limits" / f"{stage}.bin").read_bytes()):
            if width not in TAIL_START or not 0 <= address < 34048:
                raise ValueError(f"incorrect archived limit at {(stage, width, address)}")
            key = offer_key(stage, width, address)
            if key in limits:
                raise ValueError(f"duplicate archived limit at {(stage, width, address)}")
            limits[key] = bound
            lane = key % (1 << KEY_BITS)
            previous = prefix.get(lane)
            if previous is None or bound < previous:
                prefix[lane] = bound
                records += 1
    return limits, records


def row_receipts(rows):
    index = 0
    with (ARCHIVE / "candidate-packed-fees.bin").open("rb") as fees, (
        ARCHIVE / "candidate-packed-witnesses.bin"
    ).open("rb") as stages:
        for row in range(442):
            lo, hi = band(row)
            height = hi - 416
            count = height - FIRST_SCORE
            if row in rows:
                fees.seek(8 * index)
                stages.seek(2 * index)
                fee_words = struct.unpack(f"<{count}Q", fees.read(8 * count))
                stage_words = struct.unpack(f"<{count}H", stages.read(2 * count))
                yield row, lo, hi, height, fee_words, stage_words
            index += count


def census(first, past):
    limits, minima = read_limits()
    groups = {}
    counts = Counter()
    row_stats = []
    for row, lo, hi, height, fees, stages in row_receipts(range(first, past)):
        width = hi - lo
        head = matches = 0
        for offset, (fee, stage) in enumerate(zip(fees, stages)):
            address = 33537 - lo + FIRST_SCORE + offset
            key = offer_key(stage, width, address)
            archived = limits[key]
            ceiling = fee * height
            if archived > ceiling:
                raise ValueError(f"failed archived limit at row {row}, score {FIRST_SCORE + offset}")
            if fee == (archived + height - 1) // height:
                matches += 1
            if address < TAIL_START[width]:
                head += 1
                counts[width, "head"] += 1
            else:
                counts[width, "tail"] += 1
            previous = groups.get(key)
            groups[key] = (ceiling, 1) if previous is None else (min(ceiling, previous[0]), previous[1] + 1)
        row_stats.append(dict(row=row, lo=lo, hi=hi, receipts=len(fees), head=head,
                              exact_quotients=matches, last_stage=max(stages)))
    unique = Counter()
    repeated = tight = largest = 0
    for key, (smallest, multiplicity) in groups.items():
        _, width, address = split_key(key)
        part = "head" if address < TAIL_START[width] else "tail"
        unique[width, part] += 1
        repeated += multiplicity > 1
        tight += limits[key] == smallest
        largest = max(largest, multiplicity)
    areas = [dict(width=width, part=part, requests=counts[width, part], keys=unique[width, part])
             for width in (4, 16) for part in ("head", "tail")]
    return dict(first_row=first, past_row=past, requests=sum(counts.values()), distinct_keys=len(groups),
                repeated_keys=repeated, max_multiplicity=largest, exact_at_integer_cap=tight,
                exact_quotients=sum(row["exact_quotients"] for row in row_stats),
                archive_keys=len(limits), strict_prefix_minima=minima, areas=areas, rows=row_stats)


def emit_pilot(output, first, past, address, count, observed_through):
    output.mkdir(parents=True, exist_ok=True)
    ceilings = {}
    windows = []
    for row, lo, hi, height, fees, stages in row_receipts(range(first, past)):
        start = address + lo - 33537
        offset = start - FIRST_SCORE
        if not 0 <= offset < offset + count <= len(fees):
            raise ValueError(f"address window leaves row {row}")
        requested = []
        for j, (fee, stage) in enumerate(zip(fees[offset:offset + count], stages[offset:offset + count])):
            key = offer_key(stage, hi - lo, address + j)
            cap = fee * height
            ceilings[key] = min(ceilings.get(key, cap), cap)
            requested.append(key)
        row_offset = sum(band(i)[1] - 416 - FIRST_SCORE for i in range(row))
        fee_file = output / f"row{row}-pilot-fees.bin"
        fee_file.write_bytes(struct.pack(f"<{count}Q", *fees[offset:offset + count]))
        windows.append((row, start, height, row_offset + offset, fee_file, requested))
    cap = max(split_key(key)[0] for key in ceilings)
    if not cap < observed_through:
        raise ValueError(f"the selected stages require observations through {cap}")
    keys = sorted(ceilings)
    slots = {key: i for i, key in enumerate(keys)}
    key_file = output / "pilot-book-keys.bin"
    cap_file = output / "pilot-book-ceilings.bin"
    key_file.write_bytes(struct.pack(f"<{len(keys)}Q", *keys))
    cap_file.write_bytes(struct.pack(f"<{len(keys)}Q", *(ceilings[key] for key in keys)))
    definitions, claims, quotes = [], [], []
    for row, start, height, offset, fee_file, requested in windows:
        index_file = output / f"row{row}-pilot-indices.bin"
        index_file.write_bytes(struct.pack(f"<{count}Q", *(slots[key] for key in requested)))
        definitions.append(f"""
private def fees{row} : FeeBlocks := fiveFeeBlocks% {json.dumps(str(fee_file), ensure_ascii=False)} {count}
private def tape{row} : ℕ := fiveStages% {json.dumps(str(ARCHIVE / 'candidate-packed-witnesses.bin'), ensure_ascii=False)}, {offset}, {count}
private def indices{row} : FeeBlocks := fiveFeeBlocks% {json.dumps(str(index_file), ensure_ascii=False)} {count}

def fee{row} (k : ℕ) : ℕ := fees{row}.get (k-{start})
def stage{row} (k : ℕ) : ℕ := StageCap.digit tape{row} (k-{start})
def index{row} (k : ℕ) : ℕ := indices{row}.get (k-{start})

theorem refs{row} :
    checkRefs {row} fee{row} stage{row} book {len(keys)} index{row} {start} {count} = true := fiveReceiptTrue%

theorem stages{row} : checkStages stage{row} {cap} {start} {count} = true := fiveReceiptTrue%
""")
        claims.append(f"""
theorem row{row}Claim {{k : ℕ}} (low : {start} ≤ k) (high : k < {start + count}) :
    stage{row} k ≤ {cap} ∧ rowClaim (rowLeft {row}) (rowRight {row}) k fee{row} stage{row} limits :=
  claim_of_checks (limits := limits) (book := book) (rowIndex := {row}) (cap := {cap})
    (bookSize := {len(keys)}) (first := {start}) (count := {count}) (score := k)
    (fee := fee{row}) (stages := stage{row}) (index := index{row})
    (by decide) (by decide) acceptedBook refs{row} stages{row}
    ((by decide : 1664 ≤ {start}).trans low)
    (high.trans_le (by decide : {start + count} ≤ rowRight {row} - 416)) low high
""")
        quotes.append(f"""

theorem row{row}Quote {{n A p : ℕ}} (large : 2^60 ≤ n)
    (band : InFiniteScore (rowLeft {row}) (rowRight {row}) n)
    (prime : p.Prime) (cut : 8192 ≤ p) (top : (p:ℝ) < Cutpoints.edge (rowRight {row}-416:ℕ))
    (low : {start} ≤ smallScore p) (high : smallScore p < {start + count}) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.«width» n)*HalfJoint.localFee n A p 8192
      (2*rowRight {row}:ℕ) (rowRight {row}-416:ℕ)/(rowRight {row}-416:ℕ) ≤ fee{row} (smallScore p) := by
  obtain ⟨used, _, ready, room, word⟩ := row{row}Claim low high
  have observed : ObservedBlock n A (rowLeft {row}) limits 0 {observed_through} :=
    (ObservedSegment.from_seed (A:=A) FiveObservedThrough{observed_through}.segment
      FivePackedReplay.Through8.seed large (by decide) band).2
  obtain ⟨pack, physical, checked⟩ := observed (stage{row} (smallScore p)) (Nat.zero_le _)
    (used.trans_lt (by decide : {cap} < {observed_through}))
  have shape := row_shape (i := {row}) (by decide)
  exact actual_quote_of_observed (n:=n) (A:=A) (lo:=rowLeft {row}) (hi:=rowRight {row})
    (i:=stage{row} (smallScore p)) (fee:=fee{row} (smallScore p))
    shape.1 shape.2.1 shape.2.2.1 shape.2.2.2 prime cut top ready room physical checked word

#print axioms row{row}Quote
""")
    inputs = f"""import OppermannP2.HalfTerminalFiveSharedReceipts

namespace OppermannP2.HalfTerminalFive.SharedReceiptPilot

open LegendreP2 LegendreP2.FiniteSieve SharedReceipts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

private def keys : FeeBlocks := fiveFeeBlocks% {json.dumps(str(key_file), ensure_ascii=False)} {len(keys)}
private def ceilings : FeeBlocks := fiveFeeBlocks% {json.dumps(str(cap_file), ensure_ascii=False)} {len(keys)}

def book (i : ℕ) : Receipt :=
  let key := keys.get i
  ⟨⟨key >>> 17, if key.testBit 16 then 16 else 4, key % 2^16⟩, ceilings.get i⟩

{''.join(definitions)}

end OppermannP2.HalfTerminalFive.SharedReceiptPilot
"""
    accepted = f"""import FiveObservedThrough{observed_through}
import SharedReceiptPilotInputs

namespace OppermannP2.HalfTerminalFive.SharedReceiptPilot

open LegendreP2 LegendreP2.FiniteSieve SharedReceipts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

noncomputable def limits := FiveObservedThrough{observed_through}.limits

theorem acceptedBook : checkBook limits book 0 {len(keys)} = true := fiveReceiptTrue%

#print axioms acceptedBook

end OppermannP2.HalfTerminalFive.SharedReceiptPilot
"""
    local_claims = f"""import SharedReceiptPilotBook

namespace OppermannP2.HalfTerminalFive.SharedReceiptPilot

open LegendreP2 LegendreP2.FiniteSieve SharedReceipts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
set_option exponentiation.threshold 200000000

attribute [local irreducible] limits book {' '.join(f'fee{r} stage{r}' for r, *_ in windows)}
{''.join(claims)}
end OppermannP2.HalfTerminalFive.SharedReceiptPilot
"""
    module = f"""import SharedReceiptPilotClaims

namespace OppermannP2.HalfTerminalFive.SharedReceiptPilot

open LegendreP2 LegendreP2.FiniteSieve SharedReceipts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 200000
set_option exponentiation.threshold 200000000

{''.join(quotes)}
end OppermannP2.HalfTerminalFive.SharedReceiptPilot
"""
    (output / "SharedReceiptPilotInputs.lean").write_text(inputs)
    (output / "SharedReceiptPilotBook.lean").write_text(accepted)
    (output / "SharedReceiptPilotClaims.lean").write_text(local_claims)
    (output / "SharedReceiptPilot.lean").write_text(module)
    print(f"Prepared {len(keys)} shared keys for {len(windows) * count} actual row requests; maximum stage {cap}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first-row", type=int, default=0)
    parser.add_argument("--past-row", type=int, default=442)
    parser.add_argument("--per-row", action="store_true")
    parser.add_argument("--emit-pilot", type=Path, help="emit a Lean pilot for an address window")
    parser.add_argument("--address", type=int, default=14065)
    parser.add_argument("--count", type=int, default=256)
    parser.add_argument("--observed-through", type=int, default=2252)
    args = parser.parse_args()
    if not 0 <= args.first_row < args.past_row <= 442:
        parser.error("require a nonempty row range within [0, 442)")
    if args.emit_pilot is not None:
        emit_pilot(args.emit_pilot.resolve(), args.first_row, args.past_row, args.address,
                   args.count, args.observed_through)
        return
    result = census(args.first_row, args.past_row)
    if not args.per_row:
        result.pop("rows")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
