import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1648
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff666
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1648. -/

namespace OppermannP2.D9Terminal.H1648

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1648

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff666.output

private def lowerLane : ℕ := packedLowerTail% physical, 3886
private def topLane : ℕ := packedUpperTail% physical, 7067

def rough (h : ℕ) : ℕ := roughRead lowerLane 3886 h
def top (h : ℕ) : ℕ := topRead topLane 7067 h 3264 795

theorem rough_checked {h : ℕ} (last : h<1668) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1668) :
    (∑ i∈Ico 795 816,markedBitWords (expandQuarter physical) (offset h) 666 3264 i) ≤ top h :=
  top_le (start:=7067) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal666Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint666
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-666 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal666Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 666=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint666

open Lean Elab Term in
elab "terminal666Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper666 : ℕ := terminal666Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 666 3264 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-166]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-166]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper666⟩ 666 3264 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper666 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper666⟩ 666 3264 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 166 start,harmonic i)=a) (room : 166≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 166 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 166 32=1197982339115 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 166 198, harmonic i)=1197982339115 :=
  (harmonicGroup_eq 166 32).trans part0

private theorem part1 : harmonicGroup 198 32=986625188647 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 166 230, harmonic i)=2184607527762 :=
  append_harmonic 198 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 230 32=815181696816 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 166 262, harmonic i)=2999789224578 :=
  append_harmonic 230 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 262 32=686228655969 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 166 294, harmonic i)=3686017880547 :=
  append_harmonic 262 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 294 32=588803640017 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 166 326, harmonic i)=4274821520564 :=
  append_harmonic 294 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 326 32=513837436054 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 166 358, harmonic i)=4788658956618 :=
  append_harmonic 326 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 358 32=457214301724 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 166 390, harmonic i)=5245873258342 :=
  append_harmonic 358 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 390 32=417190624323 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 166 422, harmonic i)=5663063882665 :=
  append_harmonic 390 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 422 32=387492672073 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 166 454, harmonic i)=6050556554738 :=
  append_harmonic 422 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 454 32=355159652367 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 166 486, harmonic i)=6405716207105 :=
  append_harmonic 454 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 486 32=320996266476 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 166 518, harmonic i)=6726712473581 :=
  append_harmonic 486 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 518 32=289094588641 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 166 550, harmonic i)=7015807062222 :=
  append_harmonic 518 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 550 32=259650309055 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 166 582, harmonic i)=7275457371277 :=
  append_harmonic 550 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 582 32=239366987675 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 166 614, harmonic i)=7514824358952 :=
  append_harmonic 582 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 614 32=212037320834 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 166 646, harmonic i)=7726861679786 :=
  append_harmonic 614 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 646 32=177280929977 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 166 678, harmonic i)=7904142609763 :=
  append_harmonic 646 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 678 32=158961276339 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 166 710, harmonic i)=8063103886102 :=
  append_harmonic 678 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 710 32=154561562749 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 166 742, harmonic i)=8217665448851 :=
  append_harmonic 710 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 742 32=152833179306 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 166 774, harmonic i)=8370498628157 :=
  append_harmonic 742 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 774 21=102106493744 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 166 795, harmonic i)=8472605121901 :=
  append_harmonic 774 21 harmonicPrefix18 (by decide) part19

theorem harmonic_exact : (∑ i∈Ico 166 795,harmonic i)=8472605121901 :=
  harmonicPrefix19

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1648)) 186155045683+629

theorem positive_height {h : ℕ} (first : 1648≤ h) (last : h<1668) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3264/scale:ℕ):ℤ) -
      ((8472605121901+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 666 scale+131457730971 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1648
