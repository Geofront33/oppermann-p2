import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1825
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff737
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1825. -/

namespace OppermannP2.D9Terminal.H1825

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1825

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff737.output

private def lowerLane : ℕ := packedLowerTail% physical, 3548
private def topLane : ℕ := packedUpperTail% physical, 7077

def rough (h : ℕ) : ℕ := roughRead lowerLane 3548 h
def top (h : ℕ) : ℕ := topRead topLane 7077 h 3610 882

theorem rough_checked {h : ℕ} (last : h<1837) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1837) :
    (∑ i∈Ico 882 903,markedBitWords (expandQuarter physical) (offset h) 737 3610 i) ≤ top h :=
  top_le (start:=7077) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal737Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint737
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-737 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal737Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 737=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint737

open Lean Elab Term in
elab "terminal737Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper737 : ℕ := terminal737Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 737 3610 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-184]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-184]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper737⟩ 737 3610 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper737 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper737⟩ 737 3610 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 184 start,harmonic i)=a) (room : 184≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 184 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 184 32=1101130443583 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 184 216, harmonic i)=1101130443583 :=
  (harmonicGroup_eq 184 32).trans part0

private theorem part1 : harmonicGroup 216 32=915666018056 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 184 248, harmonic i)=2016796461639 :=
  append_harmonic 216 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 248 32=768253517388 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 184 280, harmonic i)=2785049979027 :=
  append_harmonic 248 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 280 32=654097093602 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 184 312, harmonic i)=3439147072629 :=
  append_harmonic 280 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 312 32=566183101326 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 184 344, harmonic i)=4005330173955 :=
  append_harmonic 312 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 344 32=496796550613 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 184 376, harmonic i)=4502126724568 :=
  append_harmonic 344 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 376 32=442310418465 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 184 408, harmonic i)=4944437143033 :=
  append_harmonic 376 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 408 32=400759419205 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 184 440, harmonic i)=5345196562238 :=
  append_harmonic 408 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 440 32=370815934788 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 184 472, harmonic i)=5716012497026 :=
  append_harmonic 440 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 472 32=347032290336 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 184 504, harmonic i)=6063044787362 :=
  append_harmonic 472 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 504 32=320197258280 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 184 536, harmonic i)=6383242045642 :=
  append_harmonic 504 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 536 32=292131372546 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 184 568, harmonic i)=6675373418188 :=
  append_harmonic 536 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 568 32=266137133083 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 184 600, harmonic i)=6941510551271 :=
  append_harmonic 568 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 600 32=241562381511 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 184 632, harmonic i)=7183072932782 :=
  append_harmonic 600 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 632 32=220346974698 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 184 664, harmonic i)=7403419907480 :=
  append_harmonic 632 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 664 32=205462587796 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 184 696, harmonic i)=7608882495276 :=
  append_harmonic 664 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 696 32=177832075361 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 184 728, harmonic i)=7786714570637 :=
  append_harmonic 696 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 728 32=151037339123 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 184 760, harmonic i)=7937751909760 :=
  append_harmonic 728 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 760 32=141396847149 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 184 792, harmonic i)=8079148756909 :=
  append_harmonic 760 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 792 32=137881257261 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 184 824, harmonic i)=8217030014170 :=
  append_harmonic 792 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 824 32=135884234816 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 184 856, harmonic i)=8352914248986 :=
  append_harmonic 824 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 856 26=110923940027 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 184 882, harmonic i)=8463838189013 :=
  append_harmonic 856 26 harmonicPrefix20 (by decide) part21

theorem harmonic_exact : (∑ i∈Ico 184 882,harmonic i)=8463838189013 :=
  harmonicPrefix21

def spatialLimit (h : ℕ) : ℕ := if h<1837 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 1825≤ h) (last : h<1837) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3610/scale:ℕ):ℤ) -
      ((8463838189013+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 737 scale+133180755922 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1825
