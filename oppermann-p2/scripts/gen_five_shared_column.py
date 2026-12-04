#!/usr/bin/env python3
"""Check one original shared-score column with a packed address comparison."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import struct

from check_five_shared_receipts import row_receipts
from gen_five_observed_assembly import write_module


def dense_module(replays, stage):
    pattern = re.compile(rf"\bdef caps{stage}\s*:\s*Limits\b")
    for replay in replays:
        for path in replay.glob("Through*.lean"):
            if path.with_suffix(".olean").is_file() and pattern.search(path.read_text()):
                return path.stem
    raise ValueError(f"no checked dense ceiling for stage {stage} in the replay directories")


def source(name, dense, first, past, score, address, width, stage, book, repeats):
    count = past-first
    path = json.dumps(str(book), ensure_ascii=False)
    benchmarks = "".join('example : directCheck=true := profileColumn% "direct"\n'
                         'example : packedCheck=true := profileColumn% "packed"\n'
                         for _ in range(repeats-1))
    eligible = "by decide" if stage == 0 else "by\n    rw [stageLevel_eq_layout (by decide)]\n    decide"
    return f"""import {dense}
import OppermannP2.HalfTerminalFiveSharedColumn
import OppermannP2.HalfTerminalFiveSparseLimitAgreement
import OppermannP2.HalfTerminalFiveHorizonVerified
import FiveArchiveThrough2428

open OppermannP2 OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open LegendreP2 LegendreP2.FiniteSieve
open Lean Elab Term
open LegendreP2.Joint.Packed (view)
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic
open private large from OppermannP2.HalfTerminalFiveHorizonVerified

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace {name}

private def denseCaps : Limits := FivePackedReplay.{dense}.caps{stage}
private def fees : FeeBlocks := fiveFeeBlocks% {path} {count}
def originalFee (j : ℕ) : ℕ := fees.get j
def rowAt (j : ℕ) : ℕ := {past-1}-j
private def heightAt (j : ℕ) : ℕ := rowRight (rowAt j)-416
private def capAt (j : ℕ) : ℕ := if j < {count} then originalFee j*heightAt j else 0
private def word : ℕ := if {width}=4 then denseCaps.narrow else denseCaps.wide

private noncomputable def directCheck : Bool := checkRange
  (fun j => cachedAt LimitArchive.bank LimitArchive.lengths {width} ({address}+{width}*j) {stage} (capAt j)) 0 {count}

private def packedCheck : Bool := checkPackedColumn word {address} {width} {count} capAt

elab "profileColumn%" label:str : term <= expected => do
  let started ← IO.monoNanosNow
  let checked ← checkReceiptEquality expected (mkConst ``Bool.true)
  let elapsed := (← IO.monoNanosNow)-started
  logInfo m!"column {{label.getString}} {{elapsed/1000}} us"
  return checked

theorem directAccepted : directCheck=true := profileColumn% "direct"
theorem packedAccepted : packedCheck=true := profileColumn% "packed"
{benchmarks}
private theorem capsFit : (List.range {count}).all (fun j => decide (capAt j < 2^72))=true := fiveReceiptTrue%

private theorem boundFits (j : ℕ) : capAt j < 2^72 := by
  by_cases live : j < {count}
  · exact of_decide_eq_true (List.all_eq_true.mp capsFit j (List.mem_range.mpr live))
  · rw [capAt,ite_eq_right live]
    decide

private theorem archiveEq : LimitArchive.limits {stage}=denseCaps :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage:=LimitArchive.bank.get {stage}) (actual:=denseCaps) fiveReceiptTrue%

private theorem row_width {{j : ℕ}} (live : j < {count}) :
    rowRight (rowAt j)-rowLeft (rowAt j)={width} := by
  unfold rowAt rowRight rowLeft
  split_ifs <;> omega

private theorem address_eq {{j : ℕ}} (live : j < {count}) :
    referenceAddress (rowLeft (rowAt j)) {score}={address}+{width}*j := by
  unfold rowAt rowLeft referenceAddress
  split_ifs <;> omega

theorem archivedQuote {{j : ℕ}} (live : j < {count}) :
    (LimitArchive.limits {stage}).read {width} (referenceAddress (rowLeft (rowAt j)) {score}) ≤
      ((originalFee j*heightAt j:ℕ):ℤ) := by
  have bound := view_le_of_checked_column (j:=j) (by decide) boundFits live packedAccepted
  rw [capAt,ite_eq_left live] at bound
  rw [archiveEq,address_eq live]
  exact bound

theorem directQuote {{j : ℕ}} (live : j < {count}) :
    (LimitArchive.limits {stage}).read {width} (referenceAddress (rowLeft (rowAt j)) {score}) ≤
      ((originalFee j*heightAt j:ℕ):ℤ) := by
  have member : j∈List.range' 0 {count} := List.mem_range'_1.mpr ⟨Nat.zero_le _,by simpa using live⟩
  have checked := List.all_eq_true.mp directAccepted j member
  change cachedAt LimitArchive.bank LimitArchive.lengths {width} ({address}+{width}*j) {stage} (capAt j)=true at checked
  rw [cachedAt_eq LimitArchive.lengths_checked,decide_eq_true_eq] at checked
  rw [LimitArchive.limits,address_eq live,CeilingStage.toLimits_read _ checked.1]
  have useful := checked.2
  rw [capAt,ite_eq_left live] at useful
  exact_mod_cast useful

theorem physicalQuote {{n A p j : ℕ}} (live : j < {count})
    (band : InFiniteScore (rowLeft (rowAt j)) (rowRight (rowAt j)) n)
    (prime : p.Prime) (cut : 8192≤p) (score : smallScore p={score})
    (top : (p:ℝ)<Cutpoints.edge (rowRight (rowAt j)-416:ℕ)) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.«width» n)*HalfJoint.localFee n A p 8192
      (2*rowRight (rowAt j):ℕ) (rowRight (rowAt j)-416:ℕ)/(rowRight (rowAt j)-416:ℕ) ≤ originalFee j := by
  have rowLive : rowAt j < 442 := by unfold rowAt; omega
  obtain ⟨lower,order,upper,span⟩ := row_shape rowLive
  have fit : rowLeft (rowAt j)≤33536 := by omega
  have below := (BuchstabTwoCut.score_lt_edge prime).mpr top
  have before : stageLevel {stage}≤{score} := {eligible}
  have early : stageLevel {stage} ≤ smallScore p := by rw [score]; exact before
  have room := (observation_geometry rowLive (by decide : {stage}≤WitnessMap.horizon) le_rfl
    (by rw [score]; decide) below).2
  obtain ⟨state,physical,check⟩ := FiveArchiveThrough2428.observed (A:=A) (large rowLive band) fit band
    {stage} (by decide) (by decide)
  have claim := archivedQuote live
  rw [←row_width live,←score] at claim
  exact actual_quote_of_observed lower order upper span prime cut top early room physical check claim

#print axioms archivedQuote
#print axioms directQuote
#print axioms physicalQuote

end {name}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("first", type=int)
    parser.add_argument("past", type=int)
    parser.add_argument("score", type=int)
    parser.add_argument("--replay", type=Path, required=True, action="append",
                        help="directory of checked dense replay modules, repeat as needed")
    parser.add_argument("--archive-proof-dir", type=Path, required=True)
    parser.add_argument("--lean-memory", type=int)
    parser.add_argument("--repeats", type=int, default=9)
    args = parser.parse_args()
    if not 0 <= args.first < args.past <= 442 or args.score < 1664 or args.repeats < 1:
        parser.error("use a nonempty row range, score at least 1664 and at least one comparison")
    archive = args.archive_proof_dir.resolve()
    if not (archive / "FiveArchiveThrough2428.olean").is_file():
        parser.error(f"no checked physical archive in {archive}")
    replays = [path.resolve() for path in args.replay]
    os.environ["LEAN_PATH"] = os.pathsep.join(filter(None, (
        str(archive), *(str(path) for path in replays), os.getenv("LEAN_PATH"))))
    position = args.score-1664
    data = []
    for row, lo, hi, height, fees, stages in row_receipts(range(args.first, args.past)):
        if position >= len(fees):
            raise ValueError(f"score {args.score} lies outside row {row}")
        data.append((args.score+33537-lo, hi-lo, stages[position], fees[position]))
    data.reverse()
    address, width, stage, _ = data[0]
    if any(a != address+width*j or span != width or q != stage for j, (a, span, q, _) in enumerate(data)):
        raise ValueError("the rows do not have equal width and one original stage at this score")
    dense = dense_module(replays, stage)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    name = f"FiveColumn{args.first}To{args.past-1}At{args.score}"
    book = output / f"{name}.bin"
    raw = struct.pack(f"<{len(data)}Q", *(v for _, _, _, v in data))
    if not book.is_file() or book.read_bytes() != raw:
        book.write_bytes(raw)
    print(f"score {args.score}, stage {stage}, {len(data)} rows, addresses {address}+{width}j", flush=True)
    lean = source(name, dense, args.first, args.past, args.score, address, width, stage, book, args.repeats)
    write_module(output, name, lean + f"\n/- Original fee SHA-256 {sha256(raw).hexdigest()} -/\n", args.lean_memory)


if __name__ == "__main__":
    main()
