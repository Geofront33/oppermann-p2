import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1361
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff544
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1361. -/

namespace OppermannP2.D9Terminal.H1361

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1361

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff544.output

private def lowerLane : ℕ := packedLowerTail% physical, 4496
private def topLane : ℕ := packedUpperTail% physical, 7073

def rough (h : ℕ) : ℕ := roughRead lowerLane 4496 h
def top (h : ℕ) : ℕ := topRead topLane 7073 h 2660 644

theorem rough_checked {h : ℕ} (last : h<1363) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1363) :
    (∑ i∈Ico 644 665,markedBitWords (expandQuarter physical) (offset h) 544 2660 i) ≤ top h :=
  top_le (start:=7073) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal544Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint544
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-544 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal544Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 544=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint544

open Lean Elab Term in
elab "terminal544Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper544 : ℕ := terminal544Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 544 2660 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-136]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-136]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper544⟩ 544 2660 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper544 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper544⟩ 544 2660 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 136 start,harmonic i)=a) (room : 136≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 136 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 136 32=1452194848644 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 136 168, harmonic i)=1452194848644 :=
  (harmonicGroup_eq 136 32).trans part0

private theorem part1 : harmonicGroup 168 32=1127453577490 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 136 200, harmonic i)=2579648426134 :=
  append_harmonic 168 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 200 32=901123310554 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 136 232, harmonic i)=3480771736688 :=
  append_harmonic 200 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 232 32=741226658248 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 136 264, harmonic i)=4221998394936 :=
  append_harmonic 232 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 264 32=625554979159 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 136 296, harmonic i)=4847553374095 :=
  append_harmonic 264 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 296 32=543825255189 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 136 328, harmonic i)=5391378629284 :=
  append_harmonic 296 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 328 32=489958566308 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 136 360, harmonic i)=5881337195592 :=
  append_harmonic 328 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 360 32=445362470053 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 136 392, harmonic i)=6326699665645 :=
  append_harmonic 360 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 392 32=394664095813 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 136 424, harmonic i)=6721363761458 :=
  append_harmonic 392 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 424 32=347283231127 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 136 456, harmonic i)=7068646992585 :=
  append_harmonic 424 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 456 32=303743578058 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 136 488, harmonic i)=7372390570643 :=
  append_harmonic 456 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 488 32=271354913169 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 136 520, harmonic i)=7643745483812 :=
  append_harmonic 488 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 520 32=221093709642 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 136 552, harmonic i)=7864839193454 :=
  append_harmonic 520 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 552 32=185806536823 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 136 584, harmonic i)=8050645730277 :=
  append_harmonic 552 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 584 32=174893748686 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 136 616, harmonic i)=8225539478963 :=
  append_harmonic 584 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 616 28=142538447305 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 136 644, harmonic i)=8368077926268 :=
  append_harmonic 616 28 harmonicPrefix14 (by decide) part15

theorem harmonic_exact : (∑ i∈Ico 136 644,harmonic i)=8368077926268 :=
  harmonicPrefix15

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1361)) 35834557138+508

theorem positive_height {h : ℕ} (first : 1361≤ h) (last : h<1363) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2660/scale:ℕ):ℤ) -
      ((8368077926268+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 544 scale+155050536920 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1361
