#!/usr/bin/env python3
"""Generate one same-width five-column batch and its directed debit receipts."""

import argparse
from array import array
from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from itertools import pairwise
import json
import os
from pathlib import Path
import struct
from tempfile import NamedTemporaryFile
from time import perf_counter

from gen_five_observed_assembly import write_module
from gen_five_receipt_arithmetic import FIRST_SCORE, FIVE, band, read_bank
from gen_five_tail_moments import BOUNDS, SCALE
from gen_joint_implicit_centered import centered_term
from scout_five_middle_moments import PRECISION, ceil_fraction, moments, read_words, ticks
from check_joint_implicit_band import rounded_up


SCORE_OFFSET = 33537
HORIZON = 2428
CHUNK = 256
LOW_COUNT = 2816 - FIRST_SCORE
INITIAL_COUNT = 3200 - FIRST_SCORE


@dataclass(frozen=True)
class Row:
    index: int
    left: int
    right: int
    shift: int
    height: int
    head_count: int
    offset: int
    low: int
    medium: int
    head: int
    middle: int
    tail: int
    margin: int

    @property
    def total(self):
        return self.low + self.medium + self.head + self.middle + self.tail


@dataclass(frozen=True)
class Pool:
    origin: int
    count: int
    active_stages: int
    keys: int
    reused: int


def shared_heads(rows, receipts):
    first_caps, repetitions = {}, {}
    with (FIVE / "candidate-packed-witnesses.bin").open("rb") as tape:
        for row in rows:
            tape.seek(2 * row.offset)
            stage_bytes = tape.read(2 * row.head_count)
            if len(stage_bytes) != 2 * row.head_count:
                raise ValueError(f"short head-stage tape for row {row.index}")
            start = FIRST_SCORE + SCORE_OFFSET - row.left
            fees = struct.iter_unpack("<Q", receipts[f"row{row.index}-head.bin"])
            for j, ((stage,), (fee,)) in enumerate(zip(struct.iter_unpack("<H", stage_bytes), fees, strict=True)):
                key = (stage << 16) | (start + j)
                value = fee * row.height
                repeated = repetitions.get(key)
                if repeated is not None:
                    count, prior = repeated
                    repetitions[key] = (count + 1, min(value, prior))
                    continue
                prior = first_caps.get(key)
                if prior is None:
                    first_caps[key] = value
                else:
                    repetitions[key] = (2, min(value, prior))
    if not repetitions:
        return None
    addresses = {}
    for key, (count, value) in repetitions.items():
        address, stage = key & 65535, key >> 16
        previous = addresses.get(address)
        if previous is None or previous[0] < count:
            addresses[address] = (count, stage, value)
    origin, past = min(addresses), max(addresses) + 1
    stages, caps, active_stages = [], [], 0
    for a in range(origin, past):
        _, stage, price = addresses.get(a, (0, HORIZON + 1, 0))
        stages.append(stage)
        caps.append(price)
        if stage <= HORIZON:
            active_stages |= 1 << stage
    receipts["pool-stages.bin"] = struct.pack(f"<{len(stages)}Q", *stages)
    receipts["pool-ceilings.bin"] = struct.pack(f"<{len(caps)}Q", *caps)
    return Pool(origin, past-origin, active_stages, len(addresses),
                sum(count-1 for count, _, _ in addresses.values()))


def initial_words(fee, low_mass, medium_mass):
    low = sum(rounded_up(v * mass, 2**70) for v, mass in zip(fee[:LOW_COUNT], low_mass, strict=True))
    medium = sum(rounded_up(max(fee[j:j+4]) * mass, 2**70)
                 for j, mass in zip(range(LOW_COUNT, INITIAL_COUNT, 4), medium_mass, strict=True))
    return low, medium


def shared_stage_prefix(rows, receipts):
    with (FIVE / "candidate-packed-witnesses.bin").open("rb") as tape:
        tape.seek(2 * rows[0].offset)
        prefix = tape.read(2 * rows[0].head_count)
        for row in rows[1:]:
            tape.seek(2 * row.offset)
            head = tape.read(min(2 * row.head_count, len(prefix)))
            mismatch = next((j for j, (left, right) in enumerate(zip(
                struct.iter_unpack("<H", prefix), struct.iter_unpack("<H", head))) if left != right), None)
            prefix = prefix[:len(head) if mismatch is None else 2 * mismatch]
    if prefix:
        receipts["head-stage-prefix.bin"] = prefix
    return len(prefix) // 2


def exports(output, first, past, address, shared_initial=False, pooled_head=False, shared_head_stages=False,
            uniform_ticks=False):
    lower, first_right = band(first)
    width = first_right - lower
    if any(band(r)[1] - band(r)[0] != width for r in range(first, past)):
        raise ValueError("the group must have one row width")
    tail_start, _, _ = BOUNDS[width]
    first_score = address + lower - SCORE_OFFSET
    count = tail_start - address
    if first_score < 3200 or count <= 0:
        raise ValueError("the shared middle must start at score 3200 or later and precede the tail")
    levels = [0] + [int(line.split()[0]) for line in
                    (FIVE / "oppermann-five-verified-group-candidates.tsv").read_text().splitlines()]
    ceilings = {a: (array("H"), array("Q")) for a in range(address, tail_start)}
    for stage in range(HORIZON + 1):
        for span, a, value in struct.iter_unpack("<BHQ", (FIVE / "limits" / f"{stage}.bin").read_bytes()):
            if span == width and address <= a < tail_start:
                choices, values = ceilings[a]
                if not values or value < values[-1]:
                    choices.append(stage)
                    values.append(value)
    mid_stages, mid_values = [], []
    for a, (choices, values) in ceilings.items():
        skip = rounded_up(max(0, FIRST_SCORE + SCORE_OFFSET - lower - a), width)
        reader = a + lower + width * skip - SCORE_OFFSET
        latest = bisect_right(levels, reader) - 1
        picked = bisect_right(choices, latest) - 1
        if picked < 0:
            raise ValueError(f"no eligible archived ceiling at address {a}, score {reader}")
        mid_stages.append(choices[picked])
        mid_values.append(values[picked])

    tail_dir = FIVE / "shared-tail"
    tail = read_words(tail_dir / f"span{width}-ceilings.bin")
    tail_totals = [int(word) for word in (tail_dir / f"span{width}-totals.txt").read_text().split()]
    shifts = [band(i)[0] - lower for i in range(first, past)]
    values = mid_values + tail[:1]
    uniform = None
    if uniform_ticks:
        uniform = max(ticks(k) for k in range(first_score + 1, first_score + count + shifts[-1] + 1))
        columns = moments(values, first_score, [0])
        columns[9] = [max(0, left-right) * uniform for left, right in pairwise(values)]
    else:
        columns = moments(values, first_score, shifts)
    totals = [sum(col) for col in columns]
    receipts = {
        "middle-stages.bin": struct.pack(f"<{count}Q", *mid_stages),
        "middle-ceilings.bin": struct.pack(f"<{count}Q", *mid_values),
        "middle-moments.txt": "".join(f"{v}\n" for v in totals).encode(),
        "middle-chunks.txt": "".join(
            " ".join(str(sum(col[j:j+CHUNK])) for j in range(0, count, CHUNK)) + "\n"
            for col in columns).encode(),
    }

    def price(words, terms, height, shift, fall_ticks):
        polynomial = sum(coefficient * (-shift)**i for i, coefficient in enumerate(words[:9]))
        return ceil_fraction(Fraction(polynomial, SCALE * height)
                             + Fraction(words[9] * fall_ticks, height * PRECISION)
                             + Fraction(words[10], height * 12001) + 6 * terms)

    charges = {int(words[0]): int(words[3]) + int(words[5]) for line in
               (FIVE / "four-layout-charges.tsv").read_text().splitlines() if (words := line.split())}
    low_mass, medium_mass = read_bank("low"), read_bank("medium")
    offset = sum(band(i)[1] - 416 - FIRST_SCORE for i in range(first))
    heads = []
    with (FIVE / "candidate-packed-fees.bin").open("rb") as tape:
        for i, shift in zip(range(first, past), shifts, strict=True):
            left, right = band(i)
            height = right - 416
            head_count = first_score + shift - FIRST_SCORE
            tape.seek(8 * offset)
            raw = tape.read(8 * head_count)
            heads.append((i, left, right, shift, height, offset, read_fee_words(raw, head_count)))
            offset += height - FIRST_SCORE
    common_words = None
    if shared_initial:
        common = [max(head[j] * height for _, _, _, _, height, _, head in heads) for j in range(INITIAL_COUNT)]
        common_words = initial_words(common, low_mass, medium_mass)
        receipts["initial-price.bin"] = struct.pack(f"<{INITIAL_COUNT}Q", *common)

    rows = []
    for i, left, right, shift, height, offset, head in heads:
        if common_words is None:
            low, medium = initial_words(head, low_mass, medium_mass)
        else:
            head[:INITIAL_COUNT] = [rounded_up(word, height) for word in common]
            low, medium = rounded_up(sum(common_words), height) + 2000, 0
        head_terms = [centered_term(k, a, b) for k, (a, b) in enumerate(
            pairwise(head[INITIAL_COUNT:] + [rounded_up(mid_values[0], height)]), start=3200)]
        middle_cost = price(totals, count, height, shift, 1)
        tail_shift = tail_start + left - SCORE_OFFSET - 7921
        tail_cost = price(tail_totals, len(tail), height, tail_shift, 21_107_000)
        debit = low + medium + sum(head_terms) + middle_cost + tail_cost
        margin = charges[left] - debit
        if margin <= 0:
            raise ValueError(f"row {i} has debit {debit} and margin {margin}")
        receipts[f"row{i}-head.bin"] = struct.pack(f"<{len(head)}Q", *head)
        receipts[f"row{i}-head-chunks.txt"] = (" ".join(
            str(sum(head_terms[j:j+CHUNK])) for j in range(0, len(head_terms), CHUNK)) + "\n").encode()
        rows.append(Row(i, left, right, shift, height, len(head), offset, low, medium,
                        sum(head_terms), middle_cost, tail_cost, margin))
    pool = shared_heads(rows, receipts) if pooled_head else None
    prefix_count = shared_stage_prefix(rows, receipts) if shared_head_stages else 0
    output.mkdir(parents=True, exist_ok=True)
    for filename, data in receipts.items():
        path = output / filename
        if path.is_file() and path.read_bytes() == data:
            continue
        with NamedTemporaryFile(dir=output, delete=False) as file:
            temporary = Path(file.name)
            file.write(data)
        temporary.replace(path)
    group_digest = sha256(b"".join(receipts[k] for k in sorted(receipts) if not k.startswith("row"))).hexdigest()
    head_digest = sha256(b"".join(receipts[k] for k in sorted(receipts) if k.startswith("row")))
    with (FIVE / "candidate-packed-witnesses.bin").open("rb") as tape:
        for row in rows:
            tape.seek(2 * row.offset)
            inside = tape.read(2 * row.head_count)
            if len(inside) != 2 * row.head_count:
                raise ValueError(f"short head-stage tape for row {row.index}")
            head_digest.update(inside)
    return width, first_score, count, rows, group_digest, head_digest.hexdigest(), common_words, pool, prefix_count, uniform


def read_fee_words(raw, count):
    if len(raw) != 8 * count:
        raise ValueError("short fee tape")
    return [word for (word,) in struct.iter_unpack("<Q", raw)]


HEADER = """
open OppermannP2 OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee lowWord lowWordFromBank lowWord_eq_bank middleWord)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000
"""


def quoted(path):
    return json.dumps(str(path), ensure_ascii=False)


def data_source(name, output, width, score, count, first, rows, tail, common_words, pool, prefix_count, uniform):
    base = rows[0].left
    columns = quoted(output / "middle-chunks.txt")
    moments = []
    for i in range(9):
        moments.append(f"""private theorem word{i} :
    momentWordAt {score} {count} bandCeiling {i}=receiptWord words {i} :=
  fiveMomentPart% {count}, momentTermAt {score} bandCeiling {i}, {columns}, {i}
""")
    cases = "\n".join(f"  · exact word{i}.symm" for i in range(9))
    shifts = ", ".join(str(row.shift) for row in rows)
    module = "OppermannP2.HalfTerminalFiveSharedBatch"
    initial = ""
    if common_words is not None:
        module += "Initial"
        low, medium = common_words
        initial = f"""
private def initialWords : FeeBlocks := fiveFeeBlocks% {quoted(output / 'initial-price.bin')} {INITIAL_COUNT}

def initialPrice (k : ℕ) : ℕ := if k < 1664 then 0 else initialWords.get (k-1664)

theorem initialZero (k : ℕ) (early : k < 1664) : initialPrice k=0 := by
  rw [initialPrice,ite_eq_left early]

theorem initialLow : lowWord initialPrice={low} :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank initialPrice={low} from fiveReceiptSum% {low})

theorem initialMedium : middleWord initialPrice={medium} := fiveReceiptSum% {medium}
"""
    if uniform is not None:
        module += "\nimport OppermannP2.HalfTerminalFiveSharedBatchUniformTicks"
    pool_source = ""
    if pool is not None or prefix_count:
        module += "\nimport OppermannP2.HalfTerminalFiveSharedHeadPool"
    if pool is not None:
        pool_source = f"""
private def poolStages : FeeBlocks := fiveFeeBlocks% {quoted(output / 'pool-stages.bin')} {pool.count}
private def poolPrices : FeeBlocks := fiveFeeBlocks% {quoted(output / 'pool-ceilings.bin')} {pool.count}

def poolMask : ℕ := {pool.active_stages}

private theorem poolChecked : checkRange (checkPoolAt LimitArchive.bank LimitArchive.lengths
    {width} {pool.origin} poolStages.get poolPrices.get) 0 {pool.count}=true :=
  fiveHeadRange% (checkPoolAt LimitArchive.bank LimitArchive.lengths
    {width} {pool.origin} poolStages.get poolPrices.get), {pool.count}

noncomputable def headPool : HeadPool LimitArchive.bank {width} :=
  headPoolOfCheck LimitArchive.lengths_checked poolStages.get poolPrices.get poolChecked
"""
    prefix_source = ""
    if prefix_count:
        prefix_source = f"""
private def commonTape : ℕ := fiveStages% {quoted(output / 'head-stage-prefix.bin')}, 0, {prefix_count}

def commonHead (k : ℕ) : ℕ := StageCap.digit commonTape (k-1664)

theorem commonHeadChecked : SharedReceipts.checkStages commonHead cap 1664 {prefix_count}=true :=
  fiveReceiptTrue%
"""
    tick_check = ""
    tick_term = f"fallingTicks {score} shifts j"
    shift_bound = "d∈shifts"
    budget_proof = "middle_cost (by decide) positive chosen moments fall rise"
    if uniform is not None:
        tick_check = f"""private theorem tickCheck : checkTicks {score+1} {score+count+rows[-1].shift+1} {uniform}=true :=
  fiveReceiptTrue%
"""
        tick_term = str(uniform)
        shift_bound = f"d≤{rows[-1].shift}"
        budget_proof = "middle_cost_uniform (by decide) positive chosen (by decide) tickCheck moments fall rise"
    return f"""import {module}
{HEADER}
namespace {name}

private def stageWords : FeeBlocks := fiveFeeBlocks% {quoted(output / 'middle-stages.bin')} {count}
private def ceilingWords : FeeBlocks := fiveFeeBlocks% {quoted(output / 'middle-ceilings.bin')} {count}
private def midStage (j : ℕ) : ℕ := stageWords.get j
private def midCeiling (j : ℕ) : ℕ := ceilingWords.get j
def bandCeiling (j : ℕ) : ℕ := if j < {count} then midCeiling j else {tail}.ceiling 0
def shifts : List ℕ := [{shifts}]
def words : List ℕ := fiveMomentWords% {quoted(output / 'middle-moments.txt')}
{initial}
{pool_source}
{prefix_source}

private theorem eligible : checkMiddle {base} {width} {first} {count} midStage=true := fiveReceiptTrue%

private theorem cached :
    sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths {width} {first}
      midStage midCeiling 0 {count}=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, {width}, {first}, midStage, midCeiling, {count}

private theorem checked : sharedLimitCheck LimitArchive.bank {width} {first} midStage midCeiling 0 {count}=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked {width} {first} midStage midCeiling 0 {count}).symm.trans cached

def envelope : SharedMiddle LimitArchive.limits {base} {width} {first} (sharedStart {width}) cap :=
  middleOfChecks midStage midCeiling (by decide) eligible checked

theorem middleRead (j : ℕ) (live : j < {count}) : envelope.ceiling ({first}+j)=bandCeiling j := by
  simp only [envelope,middleOfChecks,bandCeiling,ite_eq_left live,Nat.add_sub_cancel_left]

theorem boundary : bandCeiling {count}={tail}.ceiling 0 := by
  simp only [bandCeiling,lt_irrefl,ite_false]

{''.join(moments)}
{tick_check}
private theorem moments (r : ℕ) (live : r < 9) : receiptWord words r=momentWordAt {score} {count} bandCeiling r := by
  interval_cases r
{cases}

private theorem fall : receiptPart 0 {count}
    (fun j => (bandCeiling j-bandCeiling (j+1))*{tick_term})=receiptWord words 9 :=
  fiveMomentPart% {count}, (fun j => (bandCeiling j-bandCeiling (j+1))*{tick_term}), {columns}, 9

private theorem rise : receiptPart 0 {count} (variationTerm bandCeiling false)=receiptWord words 10 :=
  fiveMomentPart% {count}, variationTerm bandCeiling false, {columns}, 10

theorem costMiddle {{h d : ℕ}} (positive : 0 < h) (chosen : {shift_bound}) :
    (∑ j∈range {count}, (centeredFee ({score}+j+d) (up (bandCeiling j) h)
      (up (bandCeiling (j+1)) h):ℝ)) ≤ middleBudget words {count} h d :=
  {budget_proof}

end {name}
"""


def row_source(output, width, score, count, address, row, tail, shared_initial, pooled_head, prefix_count):
    i, lo, hi, h, shift = row.index, row.left, row.right, row.height, row.shift
    start = score + shift
    head = start - 3200
    tail_address = BOUNDS[width][0]
    tail_count = BOUNDS[width][1] - tail_address + 1
    tail_shift = start + count - 7921
    tail_shape = 'wide' if width == 16 else 'narrow'
    head_address = FIRST_SCORE + SCORE_OFFSET - lo
    chunks = quoted(output / f"row{i}-head-chunks.txt")
    head_proof = (f"fiveMomentPart% {head}, headTerm, {chunks}, 0" if head else "rfl")
    head_stages = f"""private def tape : ℕ := fiveStages% {quoted(FIVE / 'candidate-packed-witnesses.bin')}, {row.offset}, {row.head_count}
private def headStage (k : ℕ) : ℕ := StageCap.digit tape (k-1664)

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 {row.head_count}=true := fiveReceiptTrue%
"""
    if prefix_count:
        remaining = row.head_count - prefix_count
        start_suffix = FIRST_SCORE + prefix_count
        tape = (f"fiveStages% {quoted(FIVE / 'candidate-packed-witnesses.bin')}, "
                f"{row.offset + prefix_count}, {remaining}" if remaining else "0")
        head_stages = f"""private def suffixTape : ℕ := {tape}
private def suffixStage (k : ℕ) : ℕ := StageCap.digit suffixTape (k-{start_suffix})
private def headStage : ℕ → ℕ := stagesWithPrefix {prefix_count} commonHead suffixStage

private theorem suffixChecked : SharedReceipts.checkStages suffixStage cap {start_suffix} {remaining}=true :=
  fiveReceiptTrue%

private theorem headStages : SharedReceipts.checkStages headStage cap 1664 {row.head_count}=true :=
  stagesWithPrefix_checked (size:={prefix_count}) (rest:={remaining}) rfl commonHeadChecked suffixChecked
"""
    early = f"""private theorem low : lowWord (fun k => if k<1664 then 0 else rowFee k)={row.low} :=
  (lowWord_eq_bank _).trans
    (show lowWordFromBank (fun k => if k<1664 then 0 else rowFee k)={row.low} from fiveReceiptSum% {row.low})

private theorem medium : middleWord rowFee={row.medium} := fiveReceiptSum% {row.medium}
"""
    debit = "debit"
    bounds = "low medium"
    if shared_initial:
        early = f"""private theorem acceptedEarly : checkInitial rowFee initialPrice {h}=true := fiveReceiptTrue%

private theorem initialCost :
    ((lowWord (fun k => if k < 1664 then 0 else rowFee k)+middleWord rowFee:ℕ):ℝ) ≤ {row.low} := by
  refine (initial_budget (by decide) initialZero acceptedEarly).trans ?_
  rw [initialLow,initialMedium]
  norm_num
"""
        debit = "debit_of_initial"
        bounds = "initialCost"
    if pooled_head:
        head_check = f"""private theorem pooled : checkRange (checkHeadAt LimitArchive.lengths headPool
    poolMask {head_address} stageAt ceilingAt) 0 {row.head_count}=true :=
  fiveHeadRange% (checkHeadAt LimitArchive.lengths headPool poolMask
    {head_address} stageAt ceilingAt), {row.head_count}

private theorem headLimits : sharedLimitCheck LimitArchive.bank {width} {head_address}
    stageAt ceilingAt 0 {row.head_count}=true :=
  sharedLimitCheck_of_pool LimitArchive.lengths_checked headPool poolMask {head_address}
    0 {row.head_count} stageAt ceilingAt pooled
"""
    else:
        head_check = f"""private theorem cached : sharedLimitCheckCached LimitArchive.bank LimitArchive.lengths {width}
    {head_address} stageAt ceilingAt 0 {row.head_count}=true :=
  fiveSharedLimitCached% LimitArchive.bank, LimitArchive.lengths, {width}, {head_address}, stageAt, ceilingAt, {row.head_count}

private theorem headLimits : sharedLimitCheck LimitArchive.bank {width} {head_address}
    stageAt ceilingAt 0 {row.head_count}=true :=
  (sharedLimitCheckCached_eq LimitArchive.lengths_checked {width} {head_address}
    stageAt ceilingAt 0 {row.head_count}).symm.trans cached
"""
    return f"""
namespace Row{i}

private def head : FeeBlocks := fiveFeeBlocks% {quoted(output / f'row{i}-head.bin')} {row.head_count}
{head_stages}
private def stageAt (j : ℕ) : ℕ := headStage (1664+j)
private def ceilingAt (j : ℕ) : ℕ := head.fee (1664+j)*{h}

private def rowFee : ℕ → ℕ := fees {h} {start} {count} head.fee bandCeiling {tail}.ceiling
private def headTerm (j : ℕ) : ℕ := centeredFee (3200+j) (rowFee (3200+j)) (rowFee (3200+j+1))
private noncomputable def rowStage : ℕ → ℕ :=
  stages {lo} {hi} {address} headStage envelope.stage {tail_shape}.stage

{early}
private theorem headCost : receiptPart 0 {head} headTerm={row.head} := {head_proof}

private theorem debitBound : centeredDebit {h} rowFee≤{row.total} := by
  have middleCost : middleBudget words {count} {h} {shift}≤{row.middle} := by
    norm_num [middleBudget,momentBudget,words,receiptWord,momentScale]
  have tailCost : sharedTailBudget {tail}.words {tail_count} {h} {tail_shift}≤{row.tail} := by
    norm_num [sharedTailBudget,momentBudget,{tail}.words,receiptWord,momentScale]
  have mid := (costMiddle (h:={h}) (d:={shift}) (by decide) (by decide)).trans middleCost
  have tail := ({tail}.fee_budget (h:={h}) (d:={tail_shift}) (by decide) (by decide)).trans tailCost
  have result := {debit} (h:={h}) (a:={head}) (b:={count}) (c:={tail_count}) head.fee bandCeiling {tail}.ceiling
    rfl boundary (by decide) {bounds} headCost
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) mid
      intro j _
      rw [show 3200+{head}+j={score}+j+{shift} by omega])
    (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) tail
      intro j _
      rw [show 3200+{head}+{count}+j=7921+j+{tail_shift} by omega])
  have bound : (centeredDebit {h} rowFee:ℝ)≤{row.total} := result.trans (by norm_num)
  exact_mod_cast bound

{head_check}

private theorem checked : checkRowThrough {lo} {hi} cap rowFee rowStage LimitArchive.limits=true :=
  check_row (i:={i}) (j:={shift // width}) (start:={start}) (headCount:={row.head_count}) (midCount:={count})
    head headStage bandCeiling {tail}.ceiling (by decide) (by decide) (by decide) envelope {tail_shape}
    (by decide) (by decide) rfl middleRead {tail_shape}_ceiling headStages headLimits

theorem holds {{n : ℕ}} (inside : InFiniteScore {lo} {hi} n)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A {lo} LimitArchive.limits 0 (cap+1)) : HoldsAt n := by
  refine holdsAt_of_checked_row_through_of_positive (i:={i}) (marks:={row.total}) (by decide) inside
    rowFee rowStage LimitArchive.limits checked observed debitBound ?_
  rw [baseWord,lane_eq]
  decide +kernel

end Row{i}
"""


def verified_source(name, rows, row_modules):
    branches = []
    previous = "band.1"
    for row in rows[:-1]:
        branches.append(f"""  by_cases before{row.index} : (n+1)^128≤2^{row.right}
  · have inside : InFiniteScore {row.left} {row.right} n := ⟨{previous}, before{row.index}⟩
    exact Row{row.index}.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:={row.index}) (by decide) inside) (by decide) inside)
""")
        previous = f"(lt_of_not_ge before{row.index}).le"
    row = rows[-1]
    branches.append(f"""  have inside : InFiniteScore {row.left} {row.right} n := ⟨{previous}, band.2⟩
  exact Row{row.index}.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:={row.index}) (by decide) inside) (by decide) inside)
""")
    imports = "\n".join(f"import {module}" for module in row_modules)
    return f"""{imports}
import OppermannP2.HalfTerminalFiveHorizonVerified
import FiveArchiveThrough2428
{HEADER}
namespace {name}

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {{n : ℕ}} (band : InFiniteScore {rows[0].left} {row.right} n) : HoldsAt n := by
{''.join(branches)}
#print axioms holdsAt

end {name}
"""


def build_group(output, first, past, address, lean_memory, shared_initial, pooled_head, shared_stages,
                row_shard_size, uniform_ticks):
    lo, hi = band(first)
    first_address = BOUNDS[hi-lo][0] - 4096 if address is None else address
    name = f"FiveSharedRows{first}To{past-1}"
    receipts = output / f"{name}-receipts"
    width, score, count, rows, middle_digest, head_digest, common_words, pool, prefix_count, uniform = exports(
        receipts, first, past, first_address, shared_initial, pooled_head, shared_stages, uniform_ticks)
    print(f"width {width}, middle starts at score {score}, {count} shared middle addresses", flush=True)
    for row in rows:
        print(f"row {row.index}: debit {row.total}, margin {row.margin}", flush=True)
    if pool is not None:
        print(f"head pool checks {pool.keys} keys once and reuses {pool.reused} repeated checks", flush=True)
    if prefix_count:
        print(f"head stages share the first {prefix_count} scores among {len(rows)} rows", flush=True)
    if uniform is not None:
        print(f"shared upper ticks {uniform} across scores {score+1}–{score+count+rows[-1].shift}", flush=True)
    tail = "SharedTailWide" if width == 16 else "SharedTailNarrow"
    data = data_source(name, receipts, width, score, count, first_address, rows, tail, common_words, pool, prefix_count, uniform)
    data += f"\n/- Middle receipt SHA-256 {middle_digest} -/\n"
    if uniform is not None:
        before, marker, after = data.partition("private theorem word0")
        assert marker
        started = perf_counter()
        stage_data = before + f"\nend {name}\n\n/- Stage receipt SHA-256 {middle_digest} -/\n"
        write_module(output, name + "StageData", stage_data, lean_memory)
        if lean_memory is not None:
            print(f"{name} common stage and limit checks {perf_counter()-started:.2f} s", flush=True)
        data = f"import {name}StageData\n{HEADER}\nnamespace {name}\n\n" + marker + after
    started = perf_counter()
    write_module(output, name + "Data", data, lean_memory)
    if lean_memory is not None and uniform is not None:
        print(f"{name} common moments and variations {perf_counter()-started:.2f} s", flush=True)
    row_header = (f"import {name}Data\n{HEADER}\nnamespace {name}\n"
                  "open private lane_eq from OppermannP2.HalfTerminalFiveDebitWords\n")
    fingerprint = f"\n/- Middle receipt SHA-256 {middle_digest}\n   Head receipt SHA-256 {head_digest} -/\n"
    row_modules = []
    for index in range(0, len(rows), row_shard_size):
        shard = rows[index:index+row_shard_size]
        suffix = "" if len(rows) <= row_shard_size else f"{shard[0].index}To{shard[-1].index}"
        row_module = name + "Rows" + suffix
        row_code = "".join(row_source(receipts, width, score, count, first_address, row, tail, shared_initial,
                                      pool is not None, prefix_count)
                           for row in shard)
        row_modules.append(row_module)
        write_module(output, row_module, row_header + row_code + f"\nend {name}\n" + fingerprint, lean_memory)
    write_module(output, name, verified_source(name, rows, row_modules) + fingerprint, lean_memory)
    return name, rows[0].left, rows[-1].right


def range_source(name, groups):
    imports = "\n".join(f"import {module}" for module, _, _ in groups)
    branches = []
    previous = "band.1"
    for index, (module, lo, hi) in enumerate(groups[:-1]):
        branches.append(f"""  by_cases before{index} : (n+1)^128≤2^{hi}
  · exact {module}.holdsAt (show InFiniteScore {lo} {hi} n from ⟨{previous},before{index}⟩)
""")
        previous = f"(lt_of_not_ge before{index}).le"
    module, lo, hi = groups[-1]
    branches.append(f"  exact {module}.holdsAt (show InFiniteScore {lo} {hi} n from ⟨{previous},band.2⟩)\n")
    return f"""{imports}
{HEADER}
namespace {name}

theorem holdsAt {{n : ℕ}} (band : InFiniteScore {groups[0][1]} {hi} n) : HoldsAt n := by
{''.join(branches)}
#print axioms holdsAt

end {name}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("past", type=int)
    parser.add_argument("--first-address", type=int)
    parser.add_argument("--group-size", type=int, help="join consecutive groups of at most this size")
    parser.add_argument("--row-shard-size", type=int, default=8,
                        help="number of separate raw row checks in one Lean module")
    parser.add_argument("--shared-initial", action="store_true", help="price one common low-score numerator per group")
    parser.add_argument("--pooled-head", action="store_true", help="check recurring stage/address head keys once")
    parser.add_argument("--shared-head-stages", action="store_true", help="check a common first part of the stage tape once")
    parser.add_argument("--uniform-ticks", action="store_true", help="check one upper tick multiplier for the full group")
    parser.add_argument("--lean-memory", type=int, help="check generated modules with Lean's -M cap")
    parser.add_argument("--archive-proof-dir", type=Path,
                        help="directory containing FiveArchiveThrough2428.olean")
    args = parser.parse_args()
    if not 0 <= args.first < args.past <= 442:
        parser.error("row group must be a nonempty half-open subinterval of [0,442)")
    if args.group_size is not None and args.group_size <= 0:
        parser.error("--group-size must be positive")
    if args.row_shard_size <= 0:
        parser.error("--row-shard-size must be positive")
    args.output = args.output.resolve()
    args.output.mkdir(parents=True, exist_ok=True)
    if args.archive_proof_dir is not None:
        archive = args.archive_proof_dir.resolve()
        if not (archive / "FiveArchiveThrough2428.olean").is_file():
            parser.error(f"no checked physical archive in {archive}")
        os.environ["LEAN_PATH"] = os.pathsep.join(filter(None, (str(archive), os.getenv("LEAN_PATH"))))
    if args.group_size is None:
        build_group(args.output, args.first, args.past, args.first_address, args.lean_memory,
                    args.shared_initial, args.pooled_head, args.shared_head_stages, args.row_shard_size,
                    args.uniform_ticks)
        return
    groups = []
    first = args.first
    while first < args.past:
        width_change = 146 if first < 146 else 442
        past = min(args.past, first + args.group_size, width_change)
        groups.append(build_group(args.output, first, past, args.first_address, args.lean_memory,
                                  args.shared_initial, args.pooled_head, args.shared_head_stages, args.row_shard_size,
                                  args.uniform_ticks))
        first = past
    name = f"FiveSharedRange{args.first}To{args.past-1}"
    write_module(args.output, name, range_source(name, groups), args.lean_memory)


if __name__ == "__main__":
    main()
