import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1227
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff539
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1227. -/

namespace OppermannP2.D9Terminal.H1227

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1227

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff539.output

private def lowerLane : ℕ := packedLowerTail% physical, 4758
private def topLane : ℕ := packedUpperTail% physical, 7063

def rough (h : ℕ) : ℕ := roughRead lowerLane 4758 h
def top (h : ℕ) : ℕ := topRead topLane 7063 h 2386 576

theorem rough_checked {h : ℕ} (last : h<1232) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1232) :
    (∑ i∈Ico 576 597,markedBitWords (expandQuarter physical) (offset h) 539 2386 i) ≤ top h :=
  top_le (start:=7063) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal539Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint539
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-539 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal539Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 539=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint539

open Lean Elab Term in
elab "terminal539Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper539 : ℕ := terminal539Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 539 2386 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-134]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-134]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper539⟩ 539 2386 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper539 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper539⟩ 539 2386 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 134 start,harmonic i)=a) (room : 134≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 134 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 134 32=1416832323631 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 134 166, harmonic i)=1416832323631 :=
  (harmonicGroup_eq 134 32).trans part0

private theorem part1 : harmonicGroup 166 32=1123308265312 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 134 198, harmonic i)=2540140588943 :=
  append_harmonic 166 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 198 32=905113950653 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 134 230, harmonic i)=3445254539596 :=
  append_harmonic 198 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 230 32=761257856959 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 134 262, harmonic i)=4206512396555 :=
  append_harmonic 230 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 262 32=667334367703 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 134 294, harmonic i)=4873846764258 :=
  append_harmonic 262 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 294 32=599085765049 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 134 326, harmonic i)=5472932529307 :=
  append_harmonic 294 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 326 32=536805058553 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 134 358, harmonic i)=6009737587860 :=
  append_harmonic 326 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 358 32=467023065432 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 134 390, harmonic i)=6476760653292 :=
  append_harmonic 358 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 390 32=403921298891 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 134 422, harmonic i)=6880681952183 :=
  append_harmonic 390 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 422 32=351912509413 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 134 454, harmonic i)=7232594461596 :=
  append_harmonic 422 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 454 32=296196554588 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 134 486, harmonic i)=7528791016184 :=
  append_harmonic 454 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 486 32=234506936048 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 134 518, harmonic i)=7763297952232 :=
  append_harmonic 486 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 518 32=213260588006 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 134 550, harmonic i)=7976558540238 :=
  append_harmonic 518 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 550 26=155191523317 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 134 576, harmonic i)=8131750063555 :=
  append_harmonic 550 26 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 134 576,harmonic i)=8131750063555 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1227)) 40934241905+442

theorem positive_height {h : ℕ} (first : 1227≤ h) (last : h<1232) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2386/scale:ℕ):ℤ) -
      ((8131750063555+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 539 scale+37254912483 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1227
