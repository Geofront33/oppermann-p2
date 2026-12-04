import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1558
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff629
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1558. -/

namespace OppermannP2.D9Terminal.H1558

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1558

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff629.output

private def lowerLane : ℕ := packedLowerTail% physical, 4076
private def topLane : ℕ := packedUpperTail% physical, 7077

def rough (h : ℕ) : ℕ := roughRead lowerLane 4076 h
def top (h : ℕ) : ℕ := topRead topLane 7077 h 3084 750

theorem rough_checked {h : ℕ} (last : h<1573) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1573) :
    (∑ i∈Ico 750 771,markedBitWords (expandQuarter physical) (offset h) 629 3084 i) ≤ top h :=
  top_le (start:=7077) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal629Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint629
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-629 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal629Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 629=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint629

open Lean Elab Term in
elab "terminal629Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper629 : ℕ := terminal629Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 629 3084 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-157]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-157]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper629⟩ 629 3084 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper629 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper629⟩ 629 3084 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 157 start,harmonic i)=a) (room : 157≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 157 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 157 32=1270510401375 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 157 189, harmonic i)=1270510401375 :=
  (harmonicGroup_eq 157 32).trans part0

private theorem part1 : harmonicGroup 189 32=1026143606675 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 157 221, harmonic i)=2296654008050 :=
  append_harmonic 189 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 221 32=840358201150 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 157 253, harmonic i)=3137012209200 :=
  append_harmonic 221 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 253 32=703423516472 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 157 285, harmonic i)=3840435725672 :=
  append_harmonic 253 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 285 32=601101265477 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 157 317, harmonic i)=4441536991149 :=
  append_harmonic 285 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 317 32=524096230257 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 157 349, harmonic i)=4965633221406 :=
  append_harmonic 317 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 349 32=468236630330 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 157 381, harmonic i)=5433869851736 :=
  append_harmonic 349 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 381 32=429927666556 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 157 413, harmonic i)=5863797518292 :=
  append_harmonic 381 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 413 32=396491190004 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 157 445, harmonic i)=6260288708296 :=
  append_harmonic 413 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 445 32=357684412604 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 157 477, harmonic i)=6617973120900 :=
  append_harmonic 445 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 477 32=321007494939 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 157 509, harmonic i)=6938980615839 :=
  append_harmonic 477 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 509 32=287197177639 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 157 541, harmonic i)=7226177793478 :=
  append_harmonic 509 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 541 32=259404606573 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 157 573, harmonic i)=7485582400051 :=
  append_harmonic 541 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 573 32=233444731275 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 157 605, harmonic i)=7719027131326 :=
  append_harmonic 573 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 605 32=192824982739 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 157 637, harmonic i)=7911852114065 :=
  append_harmonic 605 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 637 32=171009142211 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 157 669, harmonic i)=8082861256276 :=
  append_harmonic 637 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 669 32=166280869579 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 157 701, harmonic i)=8249142125855 :=
  append_harmonic 669 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 701 32=164924097308 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 157 733, harmonic i)=8414066223163 :=
  append_harmonic 701 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 733 17=87304731496 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 157 750, harmonic i)=8501370954659 :=
  append_harmonic 733 17 harmonicPrefix17 (by decide) part18

theorem harmonic_exact : (∑ i∈Ico 157 750,harmonic i)=8501370954659 :=
  harmonicPrefix18

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1558)) 97064121042+593

theorem positive_height {h : ℕ} (first : 1558≤ h) (last : h<1573) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3084/scale:ℕ):ℤ) -
      ((8501370954659+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 629 scale+133232948171 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1558
