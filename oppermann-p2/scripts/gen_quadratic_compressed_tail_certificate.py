#!/usr/bin/env python3
"""Generate the checked two-panel tail budgets for the last bridge row."""

import argparse
from pathlib import Path
from struct import iter_unpack

from check_quadratic_compressed_shared import MOMENT_SCALE, TAPE_BASE, TAPE_LENGTH, rounded_up


PROJECT = Path(__file__).resolve().parents[1]
FIXTURE = Path("data/handoff-2026-12-03/quadratic/bridge-to-d9/shared-compressed-tail.bin")
CUT = 10000 - TAPE_BASE


def receipt(raw, start, stop, base=TAPE_BASE):
    first = second = third = fourth = variation = 0
    for j in range(start, stop):
        x = base + j
        word = raw[j] * MOMENT_SCALE
        first += rounded_up(word, x)
        second += word // x**2
        third += rounded_up(word, x**3)
        fourth += word // x**4
        variation += max(0, raw[j + 1] - raw[j])
    return first, second, third, fourth, variation


def literal(words):
    return "⟨" + ",".join(map(str, words)) + "⟩"


def join(proofs):
    if len(proofs) == 1:
        return proofs[0]
    middle = len(proofs) // 2
    return f"(SharedMoments.joinAt rfl {join(proofs[:middle])} {join(proofs[middle:])})"


def panel_source(raw, name, start, stop, base=TAPE_BASE, tape='raw', public=False):
    proofs = []
    visibility = '' if public else 'private '
    for left in range(start, stop, 900):
        right = min(left + 900, stop)
        proof_name = f"{name}Block{len(proofs)}"
        proofs.append(proof_name)
        yield (f"private theorem {proof_name} : SharedMoments.sumFromAt {base} {tape} {left} {right-left} ="
               f"\n  {literal(receipt(raw, left, right, base))} := by decide +kernel\n")
    yield f"{visibility}def {name}Words : SharedMoments := {literal(receipt(raw, start, stop, base))}\n"
    yield (f"{visibility}theorem {name}Checked : SharedMoments.sumFromAt {base} {tape} {start} {stop-start}={name}Words :=\n"
           f"  {join(proofs)}\n")


def source(raw):
    return "\n".join((
        """import OppermannP2.HalfTerminalQuadraticSharedMomentVerified
import OppermannP2.HalfTerminalQuadraticSharedTail

/-! Directed two-panel receipt for the final row of the compressed bridge. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Lean Elab Term Finset LegendreP2.Elementary
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

elab "compressedTailRows%" : term => do
  let some sourceDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing compressed-tail source directory"
  let bytes ← IO.FS.readBinFile (sourceDir / ".." / \"""" + str(FIXTURE) + """")
  unless bytes.size=8*22503 do throwError "incorrect compressed tail length"
  return treeExpr (bytes ++ ByteArray.mk (Array.replicate 56 0)) 0 2251

private def words : WordTree := compressedTailRows%

def raw (i : ℕ) : ℕ :=
  if i<22503 then (words.lookup (i/10) >>> (64*(i%10))) % 2^64 else 0
""",
        *panel_source(raw, "left", 0, CUT),
        *panel_source(raw, "right", CUT, TAPE_LENGTH),
        f"private theorem rawFirst : raw 0={raw[0]} := by decide +kernel\n",
        """private theorem rawLast : raw 22503=0 := by decide +kernel

private theorem rightReindexed :
    SharedMoments.sumFromAt 10000 (fun j => raw (3467+j)) 0 19036=rightWords := by
  rw [←show 6533+3467=10000 by decide,←SharedMoments.sumFromAt_shift]
  exact rightChecked

theorem final_row_tail_debit :
    (∑ j ∈ range 22503,centeredFee (8193+j) (up (raw j) 30696) (up (raw (j+1)) 30696))
      ≤ 125164521894 := by
  have momentBoundsLeft := SharedMoments.soundAt (by decide) leftChecked
  have momentBoundsRight := SharedMoments.soundAt (by decide) rightReindexed
  have left := reciprocal_sum_le_moments (base:=6533) (count:=3467) (d:=1660) raw
    (by decide) momentBoundsLeft.1 momentBoundsLeft.2.1 momentBoundsLeft.2.2.1 momentBoundsLeft.2.2.2.1
  have right := reciprocal_sum_le_moments (base:=10000) (count:=19036) (d:=1660) (fun j => raw (3467+j))
    (by decide) momentBoundsRight.1 momentBoundsRight.2.1 momentBoundsRight.2.2.1 momentBoundsRight.2.2.2.1
  have principal := reciprocal_sum_le_two_panels (base:=6533) (left:=3467) (right:=19036) (d:=1660)
    raw left right
  have bound := centered_tail_le_of_principal (base:=6533) (count:=22503) (d:=1660)
    (Y:=30696) (ticks:=21100500) raw (by decide) (by decide) rawLast
    (fun j live => by
      have fit := mem_range.mp live
      exact compressed_tail_ticks (by omega) (by omega)) principal
  have variation : rawVariation raw 22503=leftWords.variation+rightWords.variation := by
    have split := rawVariation_split raw 3467 19036
    rw [momentBoundsLeft.2.2.2.2,momentBoundsRight.2.2.2.2] at split
    exact split
  refine Nat.cast_le.mp (bound.trans ?_)
  rw [variation,rawFirst]
  norm_num [leftWords,rightWords,reciprocalMomentEnvelope,SharedMoments.scale,centeredPrecision]

#print axioms final_row_tail_debit

end OppermannP2.HalfTerminalQuadratic.CompressedTail
"""))


def unit_seam_data(raw, budgets):
    base, left, count, rows = 8066, 1934, 22631, 128
    if len(raw) != count+1 or len(budgets) != rows:
        raise ValueError("incorrect width-one file dimensions")
    yield '''import OppermannP2.HalfTerminalQuadraticSharedMomentVerified

/-! The two common panels of the width-one terminal ledger. -/

namespace OppermannP2.HalfTerminalQuadratic.UnitSeam489.Tail

open Lean Elab Term Finset LegendreP2.Elementary
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

elab "unitSeamTailWords%" : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing source directory for the unit seam"
  let file := dir / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/width1-seam489/shared-compressed-tail.bin"
  let bytes ← IO.FS.readBinFile file
  unless bytes.size=8*22631 do throwError "incorrect unit seam tail length"
  return treeExpr (bytes ++ ByteArray.mk (Array.replicate 72 0)) 0 2264

private def words : WordTree := unitSeamTailWords%

def raw (i : ℕ) : ℕ :=
  if i<22631 then (words.lookup (i/10) >>> (64*(i%10))) % 2^64 else 0

structure Receipt where
  left : SharedMoments
  price : ℕ

private def receipts : List Receipt := ['''
    yield ",\n".join(f"  ⟨{literal(receipt(raw, j, left, base))},{budgets[j]}⟩" for j in range(rows))
    yield ''']

private theorem length_eq : receipts.length=128 := by decide +kernel

def receiptAt (i : Fin 128) : Receipt := receipts[i.val]'(by simpa only [length_eq] using i.isLt)

private theorem leftChecked : SharedMoments.checkSuffixes 8066 1934 1 raw 0 (receipts.map Receipt.left)=true := by
  decide +kernel

theorem leftAt (i : Fin 128) : SharedMoments.sumFromAt 8066 raw i.val (1934-i.val)=(receiptAt i).left := by
  have fits : i.val < receipts.length := by simpa only [length_eq] using i.isLt
  have found : (receipts.map Receipt.left)[i.val]?=some (receiptAt i).left := by
    simp only [List.getElem?_map,List.getElem?_eq_getElem fits,Option.map_some,receiptAt]
  simpa only [Nat.zero_add,Nat.mul_one] using SharedMoments.checkSuffixes_sound leftChecked found
'''
    yield from panel_source(raw, "right", left, count, base, public=True)
    yield '''#print axioms leftAt
#print axioms rightChecked

end OppermannP2.HalfTerminalQuadratic.UnitSeam489.Tail
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--unit-seam", action="store_true", help="generate the unit-width tail for the height 489 seam")
    args = parser.parse_args()
    if args.unit_seam:
        directory = PROJECT / FIXTURE.parent / "width1-seam489"
        raw = [word for word, in iter_unpack("<Q", (directory / FIXTURE.name).read_bytes())]
        pairs = [tuple(map(int, line.split())) for line in (directory / "shared-ledger.tsv").read_text().splitlines()]
        if [item[0] for item in pairs] != list(range(31168,31296)):
            raise ValueError("unexpected unit seam scores")
        output = args.output or PROJECT / "OppermannP2/HalfTerminalQuadraticUnitSeam489TailData.lean"
        output.write_text("\n".join(unit_seam_data(raw + [0], [item[-2] for item in reversed(pairs)])))
        return
    raw = [word for (word,) in iter_unpack("<Q", (PROJECT / FIXTURE).read_bytes())]
    if len(raw) != TAPE_LENGTH:
        raise ValueError("incorrect compressed tail length")
    output = args.output or PROJECT / "OppermannP2/HalfTerminalQuadraticCompressedShared.lean"
    output.write_text(source(raw + [0]))


if __name__ == "__main__":
    main()
