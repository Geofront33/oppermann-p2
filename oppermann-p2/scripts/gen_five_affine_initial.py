#!/usr/bin/env python3
"""Use two affine coefficient moments to certify the initial debit of a row group."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

from check_five_shared_receipts import row_receipts
from check_joint_implicit_band import rounded_up
from gen_five_observed_assembly import write_module
from gen_five_receipt_arithmetic import read_bank
from gen_five_shared_batch import INITIAL_COUNT, LOW_COUNT, initial_words


SCALE = 2**70


def affine_caps(columns, distance):
    bases, slopes, lifts = [], [], []
    raw_failures = 0
    for values in columns:
        base = distance * values[0]
        slope = values[-1] - values[0]
        if slope < 0:
            raise ValueError("this nonnegative-slope template needs a decreasing column split separately")
        excess = [distance * value - (base + row * slope) for row, value in enumerate(values)]
        lift = max(excess)
        bases.append(base + lift)
        slopes.append(slope)
        lifts.append(lift)
        raw_failures += sum(gap > 0 for gap in excess)
    return bases, slopes, lifts, raw_failures


def quoted(path):
    return json.dumps(str(path), ensure_ascii=False)


def lean_source(output, name, rows, moment0, moment1):
    result = f"""import OppermannP2.HalfTerminalFiveSharedAffineInitial
import OppermannP2.HalfTerminalFiveSharedHeadPool

open OppermannP2 OppermannP2.HalfTerminalFive OppermannP2.HalfTerminalFive.SharedBatch
open LegendreP2.Elementary (up)
open LegendreP2.Joint.PrimeSegments (scoreAt)
open HalfTerminalQuadratic (lowWord middleWord fourFees)

set_option Elab.async false
set_option maxRecDepth 75000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace {name}

private def loBase : FeeBlocks := fiveFeeBlocks% {quoted(output / 'low-base.bin')} {LOW_COUNT}
private def loSlope : FeeBlocks := fiveFeeBlocks% {quoted(output / 'low-slope.bin')} {LOW_COUNT}
private def medBase : FeeBlocks := fiveFeeBlocks% {quoted(output / 'middle-base.bin')} 96
private def medSlope : FeeBlocks := fiveFeeBlocks% {quoted(output / 'middle-slope.bin')} 96

def lowBase (k : ℕ) : ℕ := if k < 1664 then 0 else loBase.fee k
def lowSlope (k : ℕ) : ℕ := if k < 1664 then 0 else loSlope.fee k
def mediumBase : ℕ → ℕ := medBase.get
def mediumSlope : ℕ → ℕ := medSlope.get

theorem baseMoment : lowAffineMoment lowBase+mediumAffineMoment mediumBase={moment0} :=
  fiveReceiptSum% {moment0}

theorem slopeMoment : lowAffineMoment lowSlope+mediumAffineMoment mediumSlope={moment1} :=
  fiveReceiptSum% {moment1}
"""
    for row, shift, denominator, upper in rows:
        result += f"""
namespace Row{row}

private def original : FeeBlocks := fiveFeeBlocks% {quoted(output / f'row{row}-initial.bin')} {INITIAL_COUNT}
def fee : ℕ → ℕ := original.fee

private theorem lowCheck : checkRange
    (fun k => decide (fee k≤up (lowBase k+{shift}*lowSlope k) {denominator})) 1664 {LOW_COUNT}=true :=
  fiveReceiptTrue%

private theorem mediumCheck : checkRange
    (fun i => decide (fourFees fee (scoreAt i)≤up (mediumBase i+{shift}*mediumSlope i) {denominator})) 0 96=true :=
  fiveReceiptTrue%

theorem initialDebit : lowWord (fun k => if k < 1664 then 0 else fee k)+middleWord fee≤{upper} := by
  have lo (k : ℕ) (active : 1664≤k) (early : k < 2816) :
      fee k≤up (lowBase k+{shift}*lowSlope k) {denominator} :=
    of_decide_eq_true (List.all_eq_true.mp lowCheck k (List.mem_range'_1.mpr ⟨active,by omega⟩))
  have med (i : ℕ) (live : i < 96) :
      fourFees fee (scoreAt i)≤up (mediumBase i+{shift}*mediumSlope i) {denominator} :=
    of_decide_eq_true (List.all_eq_true.mp mediumCheck i (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  have bound := affine_initial_budget fee lowBase lowSlope mediumBase mediumSlope
    (j:={shift}) (h:={denominator}) (by decide) lo med
  rw [baseMoment,slopeMoment] at bound
  have charge : ((lowWord (fun k => if k < 1664 then 0 else fee k)+middleWord fee:ℕ):ℝ)≤{upper} :=
    bound.trans (by norm_num)
  exact_mod_cast charge

end Row{row}
"""
    return result + f"\n#print axioms Row{rows[-1][0]}.initialDebit\n\nend {name}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("past", type=int)
    parser.add_argument("--lean-memory", type=int)
    args = parser.parse_args()
    if not 0 <= args.first < args.past <= 442 or args.past-args.first < 2:
        parser.error("choose at least two consecutive rows in the five-column range")
    data = list(row_receipts(range(args.first,args.past)))
    if len({hi-lo for _,lo,hi,*_ in data}) != 1:
        parser.error("all rows must have the same width")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    distance = args.past-args.first-1
    originals = [fee[:INITIAL_COUNT] for *_,fee,_ in data]
    raw = [tuple(n*row[3] for n in fee) for row,fee in zip(data,originals,strict=True)]
    low = [row[:LOW_COUNT] for row in raw]
    mid = [tuple(max(row[i:i+4]) for i in range(LOW_COUNT,INITIAL_COUNT,4)) for row in raw]
    la, lb, lr, ld = affine_caps(zip(*low,strict=True),distance)
    ma, mb, mr, md = affine_caps(zip(*mid,strict=True),distance)
    coeff = {"low-base.bin":la, "low-slope.bin":lb, "middle-base.bin":ma, "middle-slope.bin":mb}
    lo_mass,mid_mass=read_bank("low"),read_bank("medium")
    moment0=sum(a*w for a,w in zip(la+ma,lo_mass+mid_mass,strict=True))
    moment1=sum(b*w for b,w in zip(lb+mb,lo_mass+mid_mass,strict=True))
    errors = []
    candidates=[]
    for j, (row, _, _, h, fee, _) in enumerate(data):
        denominator=distance*h
        admissible = [rounded_up(a+j*b,denominator) for a,b in zip(la+ma,lb+mb,strict=True)]
        actual=sum(initial_words(fee,lo_mass,mid_mass))
        outward=sum(rounded_up(v*w,SCALE) for v,w in zip(admissible,lo_mass+mid_mass,strict=True))
        bound=rounded_up(moment0+j*moment1,denominator*SCALE)+2000
        if outward < actual or bound < outward:
            raise ValueError(f"bad initial affine budget for row {row}")
        coeff[f"row{row}-initial.bin"]=list(originals[j])
        candidates.append((row,j,denominator,bound))
        errors.append((row,outward-actual,bound-outward,bound-actual))
    digest=sha256()
    for name,values in sorted(coeff.items()):
        packed=struct.pack(f"<{len(values)}Q",*values)
        (output/name).write_bytes(packed)
        digest.update(packed)
    print(f"base moment {moment0}, slope moment {moment1}",flush=True)
    print(f"uncorrected raw comparisons fail {ld+md} times; maximum scaled lift {max(lr+mr)}",flush=True)
    for row,exact_delta,round_budget,bound_delta in errors:
        print(f"row {row}, affine envelope adds {exact_delta}, moment rounding allowance {round_budget}, total {bound_delta}",flush=True)
    name=f"FiveAffineInitial{args.first}To{args.past-1}"
    lean=lean_source(output,name,candidates,moment0,moment1)
    write_module(output,name,lean+f"\n/- Affine receipt SHA-256 {digest.hexdigest()} -/\n",args.lean_memory)


if __name__ == "__main__":
    main()
