import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1692
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff675
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1692. -/

namespace OppermannP2.D9Terminal.H1692

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1692

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff675.output

private def lowerLane : ℕ := packedLowerTail% physical, 3830
private def topLane : ℕ := packedUpperTail% physical, 7059

def rough (h : ℕ) : ℕ := roughRead lowerLane 3830 h
def top (h : ℕ) : ℕ := topRead topLane 7059 h 3312 807

theorem rough_checked {h : ℕ} (last : h<1696) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1696) :
    (∑ i∈Ico 807 828,markedBitWords (expandQuarter physical) (offset h) 675 3312 i) ≤ top h :=
  top_le (start:=7059) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal675Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint675
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-675 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal675Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 675=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint675

open Lean Elab Term in
elab "terminal675Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper675 : ℕ := terminal675Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 675 3312 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-168]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-168]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper675⟩ 675 3312 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper675 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper675⟩ 675 3312 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 168 start,harmonic i)=a) (room : 168≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 168 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 168 32=1174336427238 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 168 200, harmonic i)=1174336427238 :=
  (harmonicGroup_eq 168 32).trans part0

private theorem part1 : harmonicGroup 200 32=977997923527 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 168 232, harmonic i)=2152334350765 :=
  append_harmonic 200 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 232 32=809348401027 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 168 264, harmonic i)=2961682751792 :=
  append_harmonic 232 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 264 32=681462123441 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 168 296, harmonic i)=3643144875233 :=
  append_harmonic 264 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 296 32=584368015604 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 168 328, harmonic i)=4227512890837 :=
  append_harmonic 296 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 328 32=508902537480 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 168 360, harmonic i)=4736415428317 :=
  append_harmonic 328 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 360 32=450897808436 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 168 392, harmonic i)=5187313236753 :=
  append_harmonic 360 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 392 32=408730592838 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 168 424, harmonic i)=5596043829591 :=
  append_harmonic 392 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 424 32=378487730265 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 168 456, harmonic i)=5974531559856 :=
  append_harmonic 424 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 456 32=349612805329 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 168 488, harmonic i)=6324144365185 :=
  append_harmonic 456 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 488 32=316287472086 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 168 520, harmonic i)=6640431837271 :=
  append_harmonic 488 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 520 32=285627662855 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 168 552, harmonic i)=6926059500126 :=
  append_harmonic 520 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 552 32=256634546586 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 168 584, harmonic i)=7182694046712 :=
  append_harmonic 552 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 584 32=231161799476 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 168 616, harmonic i)=7413855846188 :=
  append_harmonic 584 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 616 32=212056688460 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 168 648, harmonic i)=7625912534648 :=
  append_harmonic 616 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 648 32=178415318683 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 168 680, harmonic i)=7804327853331 :=
  append_harmonic 648 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 680 32=150267788042 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 168 712, harmonic i)=7954595641373 :=
  append_harmonic 680 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 712 32=141357295115 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 168 744, harmonic i)=8095952936488 :=
  append_harmonic 712 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 744 32=133401234708 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 168 776, harmonic i)=8229354171196 :=
  append_harmonic 744 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 776 31=116520864315 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 168 807, harmonic i)=8345875035511 :=
  append_harmonic 776 31 harmonicPrefix18 (by decide) part19

theorem harmonic_exact : (∑ i∈Ico 168 807,harmonic i)=8345875035511 :=
  harmonicPrefix19

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1692)) 31286320684+639

theorem positive_height {h : ℕ} (first : 1692≤ h) (last : h<1696) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3312/scale:ℕ):ℤ) -
      ((8345875035511+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 675 scale+158393579460 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1692
