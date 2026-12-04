#!/usr/bin/env python3
"""Build Lean checker inputs for a refined half row using its witness CSV."""

import argparse
import csv
from functools import cache
from math import isqrt
from pathlib import Path

from generate_joint_first_clamped_refined_picks import branch


def checks(namespace, prices_module, count, hi):
    staged = []

    def checked(start, length):
        name = f"block{start}_{length}"
        if length <= 32:
            proof = "by decide +kernel"
        else:
            half = length//2
            left = checked(start,half)
            right = checked(start+half,length-half)
            proof = (f"\n  check_join (G:=geometry) (hi:={hi}) (picked:=picked) (price:=price)\n"
                     f"    (start:={start}) (left:={half}) (right:={length-half}) {left} {right}")
        staged.append(f"private theorem {name} : feeCheck {start} {length} = true := {proof}")
        return name

    final = checked(2048,count)
    return "\n\n".join([
        f"import OppermannP2.{prices_module}",
        f"namespace {namespace}",
        "open RefinedFamily",
        "set_option Elab.async false\nset_option maxRecDepth 50000\nset_option maxHeartbeats 0",
        *staged,
        f"theorem checked : feeCheck 2048 {count} = true := {final}",
        f"end {namespace}\n",
    ])


FEE_DENOMINATOR = 1 << 70


@cache
def small_fee_bins():
    cap = 1 << 22
    sieve = bytearray(b"\1")*cap
    sieve[:2] = b"\0\0"
    for p in range(2,isqrt(cap)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\0"*((cap-1-p*p)//p+1)
    masses, counts = [0]*768, [0]*768
    for p in range(1 << 16,cap):
        if sieve[p]:
            slot = (p**128).bit_length()-1-2048
            masses[slot] += (FEE_DENOMINATOR+p-1)//p
            counts[slot] += 1
    return tuple(masses), tuple(counts)


def aggregate(fees, lo, hi, base):
    masses, counts = small_fee_bins()
    small = sum(c+f*m//FEE_DENOMINATOR for c,f,m in zip(counts,fees,masses))
    Y = hi-336
    tail_max, high = 0, 0
    for k in range(Y-1,2815,-1):
        tail_max = max(tail_max,fees[k-2048])
        high += (tail_max+k-1)//k
    endpoint = (400000*tail_max+1518**3-1)//1518**3
    mark = small+high+endpoint
    Q = 1 << 43
    square_denominator = 5*(1 << 16)*Y
    exponent = min(50,max(0,(lo-1)//128-(2*hi+383)//384))
    square = (2*Q*(2048-672+256)+square_denominator-1)//square_denominator
    square += (4*Q+(1 << exponent)-1)//(1 << exponent)
    gross = base*(3*Y-2*hi)//Y
    return small,tail_max,high,mark,gross-mark-square


def certification(namespace, checks_module, name, lo, hi, base, fees):
    small, tail_max, high, mark, margin = aggregate(fees,lo,hi,base)
    if margin <= 0:
        raise ValueError(f"nonpositive preliminary row margin {margin}")
    return f"""import OppermannP2.HalfJointRefinedFamilyRow
import OppermannP2.{checks_module}

namespace {namespace}

open LegendreP2 FiniteSieve BuchstabRead RefinedFamily
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (baseWord)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold {lo}

private def suffixInput (k : ℕ) : ℕ := price (2816+k)

private theorem suffix_checked :
    ScanCert suffixInput 0 {hi-336-2816} (0,0) ({tail_max},{high}) :=
  refinedFeeScan% suffixInput, "{name}",{len(fees)}

private theorem small_checked :
    BuchstabTwoCut.smallFee price (SimdReadData.flatBins 16) = {small} := by
  decide +kernel

theorem word_checked : markWord 16 (height {hi}) price = {mark} :=
  (word_of_scan (Y:=height {hi}) (f:=price) (result:=({tail_max},{high}))
    (small:={small}) suffix_checked small_checked).trans (by decide +kernel)

theorem rough_checked : digit baseWord.b geometry.offset = {base} := by
  decide +kernel

theorem margin :
    grossWord {base} {hi} (height {hi}) -
      ({mark} + squareWords {lo} {hi} 16 (height {hi}) Grid.Q) = {margin} ∧
    {mark} + squareWords {lo} {hi} 16 (height {hi}) Grid.Q <
      grossWord {base} {hi} (height {hi}) := by
  decide +kernel

theorem certified (theta : Theta4) (root : ThetaRoot) {{n : ℕ}}
    (row : InFiniteScore {lo} {hi} n) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^{lo})) (row.1.trans cap)
  exact holdsAt_of_prices geometry theta root (hi:={hi}) (picked:=picked) (price:=price)
    (roughWord:={base}) (marks:={mark}) large (by decide) (by decide) (by decide)
    row rough_checked word_checked checked margin.2

#print axioms certified

end {namespace}
"""


def pack_witnesses(rows, lo, hi, quartets=False):
    shift = 25728-lo
    height = hi-336
    if len(rows) != height-2048:
        raise ValueError("refined witness vector has the wrong length")
    runs = []
    packed = bytearray()
    for k, (score, stage, option, address, raw, fee) in enumerate(rows,start=2048):
        level = 2048+4*stage if stage <= 320 else 3328+64*(stage-320)
        minimum = (max(raw,0)+height-1)//height
        if (score != k or not 0 <= stage <= 372 or option != 0 or
                address != 4*((k+shift+4)//4) or level > k or 2*level+height > 2*hi or
                fee < minimum or (not quartets and fee != minimum) or fee >= 1 << 40):
            raise ValueError(f"invalid refined witness at score {k}")
        if quartets:
            origin = rows[(k-2048)//4*4]
            if stage != origin[1] or fee != origin[-1]:
                raise ValueError(f"stage and fee do not agree within the group ending at {k}")
        packed.extend(fee.to_bytes(5,"little"))
        if not runs or runs[-1][1] != stage:
            runs.append((k,stage))
    return runs,packed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("fees", type=Path)
    parser.add_argument("prices", type=Path)
    parser.add_argument("checks", type=Path)
    parser.add_argument("--namespace", required=True)
    parser.add_argument("--low", type=int, required=True)
    parser.add_argument("--high", type=int, required=True)
    parser.add_argument("--verified", type=Path)
    parser.add_argument("--base", type=int)
    args = parser.parse_args()
    shift = 25728-args.low
    height = args.high-336
    count = height-2048
    if not 0 <= shift <= 25328 or shift % 4 or count <= 0:
        parser.error("row has incompatible refined geometry")
    if not args.namespace.isidentifier():
        parser.error("the namespace suffix must be a Lean identifier")
    if (args.verified is None) != (args.base is None):
        parser.error("supply both --verified and the archived --base word")
    with args.witnesses.open(newline="") as source:
        rows = [tuple(map(int,row)) for row in csv.reader(source)]
    runs,packed = pack_witnesses(rows,args.low,args.high)
    args.fees.write_bytes(packed)
    namespace = "OppermannP2.HalfJoint."+args.namespace
    tree = branch(runs,"  ")
    args.prices.write_text(f"""import OppermannP2.HalfJointRefinedFamilyPrices

namespace {namespace}

open RefinedFamily LegendreP2.FiniteSieve.BuchstabRead

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def geometry : Geometry := ⟨{shift//4},by decide⟩

def picked (k : ℕ) : ℕ :=
{tree}

def quotes : Words := refinedFeeQuotes% "{args.fees.name}",{count}

def price (k : ℕ) : ℕ := quotes.cell (k-2048)

noncomputable abbrev feeCheck := check geometry {args.high} picked price

end {namespace}
""")
    args.checks.write_text(checks(namespace,args.prices.stem,count,args.high))
    if args.verified is not None:
        args.verified.write_text(certification(namespace,args.checks.stem,args.fees.name,
            args.low,args.high,args.base,[row[-1] for row in rows]))


if __name__ == "__main__":
    main()
