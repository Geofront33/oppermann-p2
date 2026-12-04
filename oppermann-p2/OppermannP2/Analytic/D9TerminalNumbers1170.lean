import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1170
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff512
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1170. -/

namespace OppermannP2.D9Terminal.H1170

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1170

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff512.output

private def lowerLane : ℕ := packedLowerTail% physical, 4878
private def topLane : ℕ := packedUpperTail% physical, 7067

def rough (h : ℕ) : ℕ := roughRead lowerLane 4878 h
def top (h : ℕ) : ℕ := topRead topLane 7067 h 2272 547

theorem rough_checked {h : ℕ} (last : h<1172) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1172) :
    (∑ i∈Ico 547 568,markedBitWords (expandQuarter physical) (offset h) 512 2272 i) ≤ top h :=
  top_le (start:=7067) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal512Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint512
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-512 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal512Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 512=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint512

open Lean Elab Term in
elab "terminal512Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper512 : ℕ := terminal512Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 512 2272 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-128]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-128]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper512⟩ 512 2272 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper512 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper512⟩ 512 2272 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 128 start,harmonic i)=a) (room : 128≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 128 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 128 32=1512775472022 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 128 160, harmonic i)=1512775472022 :=
  (harmonicGroup_eq 128 32).trans part0

private theorem part1 : harmonicGroup 160 32=1154626283059 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 128 192, harmonic i)=2667401755081 :=
  append_harmonic 160 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 192 32=924043155647 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 128 224, harmonic i)=3591444910728 :=
  append_harmonic 192 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 224 32=775270140439 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 128 256, harmonic i)=4366715051167 :=
  append_harmonic 224 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 256 32=680388295261 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 128 288, harmonic i)=5047103346428 :=
  append_harmonic 256 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 288 32=608866716349 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 128 320, harmonic i)=5655970062777 :=
  append_harmonic 288 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 320 32=537676243623 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 128 352, harmonic i)=6193646306400 :=
  append_harmonic 320 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 352 32=463989022986 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 128 384, harmonic i)=6657635329386 :=
  append_harmonic 352 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 384 32=396398145903 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 128 416, harmonic i)=7054033475289 :=
  append_harmonic 384 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 416 32=344674550379 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 128 448, harmonic i)=7398708025668 :=
  append_harmonic 416 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 448 32=270006619723 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 128 480, harmonic i)=7668714645391 :=
  append_harmonic 448 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 480 32=230586698355 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 128 512, harmonic i)=7899301343746 :=
  append_harmonic 480 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 512 32=207447016097 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 128 544, harmonic i)=8106748359843 :=
  append_harmonic 512 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 544 3=17316276237 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 128 547, harmonic i)=8124064636080 :=
  append_harmonic 544 3 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 128 547,harmonic i)=8124064636080 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1170)) 44148923048+419

theorem positive_height {h : ℕ} (first : 1170≤ h) (last : h<1172) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2272/scale:ℕ):ℤ) -
      ((8124064636080+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 512 scale+40275179289 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1170
