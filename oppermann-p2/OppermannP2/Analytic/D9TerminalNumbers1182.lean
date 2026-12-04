import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1182
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff517
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1182. -/

namespace OppermannP2.D9Terminal.H1182

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1182

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff517.output

private def lowerLane : ℕ := packedLowerTail% physical, 4852
private def topLane : ℕ := packedUpperTail% physical, 7065

def rough (h : ℕ) : ℕ := roughRead lowerLane 4852 h
def top (h : ℕ) : ℕ := topRead topLane 7065 h 2296 553

theorem rough_checked {h : ℕ} (last : h<1185) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1185) :
    (∑ i∈Ico 553 574,markedBitWords (expandQuarter physical) (offset h) 517 2296 i) ≤ top h :=
  top_le (start:=7065) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal517Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint517
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-517 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal517Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 517=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint517

open Lean Elab Term in
elab "terminal517Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper517 : ℕ := terminal517Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 517 2296 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-129]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-129]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper517⟩ 517 2296 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper517 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper517⟩ 517 2296 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 129 start,harmonic i)=a) (room : 129≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 129 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 129 32=1490213816196 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 129 161, harmonic i)=1490213816196 :=
  (harmonicGroup_eq 129 32).trans part0

private theorem part1 : harmonicGroup 161 32=1150156737067 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 129 193, harmonic i)=2640370553263 :=
  append_harmonic 161 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 193 32=921412165334 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 129 225, harmonic i)=3561782718597 :=
  append_harmonic 193 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 225 32=772834654577 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 129 257, harmonic i)=4334617373174 :=
  append_harmonic 225 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 257 32=677876162438 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 129 289, harmonic i)=5012493535612 :=
  append_harmonic 257 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 289 32=606110049796 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 129 321, harmonic i)=5618603585408 :=
  append_harmonic 289 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 321 32=537758991307 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 129 353, harmonic i)=6156362576715 :=
  append_harmonic 321 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 353 32=464608604813 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 129 385, harmonic i)=6620971181528 :=
  append_harmonic 353 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 385 32=398162029722 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 129 417, harmonic i)=7019133211250 :=
  append_harmonic 385 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 417 32=346842709587 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 129 449, harmonic i)=7365975920837 :=
  append_harmonic 417 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 449 32=275603684403 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 129 481, harmonic i)=7641579605240 :=
  append_harmonic 449 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 481 32=230216152740 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 129 513, harmonic i)=7871795757980 :=
  append_harmonic 481 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 513 32=210097864356 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 129 545, harmonic i)=8081893622336 :=
  append_harmonic 513 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 545 8=47236694218 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 129 553, harmonic i)=8129130316554 :=
  append_harmonic 545 8 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 129 553,harmonic i)=8129130316554 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1182)) 40505408683+424

theorem positive_height {h : ℕ} (first : 1182≤ h) (last : h<1185) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2296/scale:ℕ):ℤ) -
      ((8129130316554+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 517 scale+40874705640 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1182
