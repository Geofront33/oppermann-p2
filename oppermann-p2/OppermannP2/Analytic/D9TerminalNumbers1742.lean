import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1742
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff695
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1742. -/

namespace OppermannP2.D9Terminal.H1742

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1742

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff695.output

private def lowerLane : ℕ := packedLowerTail% physical, 3730
private def topLane : ℕ := packedUpperTail% physical, 7059

def rough (h : ℕ) : ℕ := roughRead lowerLane 3730 h
def top (h : ℕ) : ℕ := topRead topLane 7059 h 3410 832

theorem rough_checked {h : ℕ} (last : h<1746) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1746) :
    (∑ i∈Ico 832 853,markedBitWords (expandQuarter physical) (offset h) 695 3410 i) ≤ top h :=
  top_le (start:=7059) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal695Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint695
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-695 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal695Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 695=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint695

open Lean Elab Term in
elab "terminal695Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper695 : ℕ := terminal695Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 695 3410 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-173]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-173]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper695⟩ 695 3410 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper695 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper695⟩ 695 3410 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 173 start,harmonic i)=a) (room : 173≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 173 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 173 32=1143590791777 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 173 205, harmonic i)=1143590791777 :=
  (harmonicGroup_eq 173 32).trans part0

private theorem part1 : harmonicGroup 205 32=957370204687 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 173 237, harmonic i)=2100960996464 :=
  append_harmonic 205 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 237 32=796064482908 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 173 269, harmonic i)=2897025479372 :=
  append_harmonic 237 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 269 32=672434051720 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 173 301, harmonic i)=3569459531092 :=
  append_harmonic 269 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 301 32=578064382058 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 173 333, harmonic i)=4147523913150 :=
  append_harmonic 301 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 333 32=503980314625 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 173 365, harmonic i)=4651504227775 :=
  append_harmonic 333 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 365 32=446435654834 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 173 397, harmonic i)=5097939882609 :=
  append_harmonic 365 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 397 32=403632250428 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 173 429, harmonic i)=5501572133037 :=
  append_harmonic 397 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 429 32=372709763739 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 173 461, harmonic i)=5874281896776 :=
  append_harmonic 429 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 461 32=346670607484 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 173 493, harmonic i)=6220952504260 :=
  append_harmonic 461 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 493 32=315802680642 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 173 525, harmonic i)=6536755184902 :=
  append_harmonic 493 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 525 32=286432531793 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 173 557, harmonic i)=6823187716695 :=
  append_harmonic 525 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 557 32=258160951048 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 173 589, harmonic i)=7081348667743 :=
  append_harmonic 557 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 589 32=232169950303 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 173 621, harmonic i)=7313518618046 :=
  append_harmonic 589 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 621 32=214688464264 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 173 653, harmonic i)=7528207082310 :=
  append_harmonic 621 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 653 32=187521248925 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 173 685, harmonic i)=7715728331235 :=
  append_harmonic 653 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 685 32=156126170542 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 173 717, harmonic i)=7871854501777 :=
  append_harmonic 685 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 717 32=140470536552 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 173 749, harmonic i)=8012325038329 :=
  append_harmonic 717 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 749 32=133491317985 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 173 781, harmonic i)=8145816356314 :=
  append_harmonic 749 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 781 32=124224170534 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 173 813, harmonic i)=8270040526848 :=
  append_harmonic 781 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 813 19=65889335834 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 173 832, harmonic i)=8335929862682 :=
  append_harmonic 813 19 harmonicPrefix19 (by decide) part20

theorem harmonic_exact : (∑ i∈Ico 173 832,harmonic i)=8335929862682 :=
  harmonicPrefix20

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1742)) 40682000710+659

theorem positive_height {h : ℕ} (first : 1742≤ h) (last : h<1746) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3410/scale:ℕ):ℤ) -
      ((8335929862682+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 695 scale+158158496229 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1742
