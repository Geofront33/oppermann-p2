import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1242
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff545
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1242. -/

namespace OppermannP2.D9Terminal.H1242

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1242

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff545.output

private def lowerLane : ℕ := packedLowerTail% physical, 4728
private def topLane : ℕ := packedUpperTail% physical, 7061

def rough (h : ℕ) : ℕ := roughRead lowerLane 4728 h
def top (h : ℕ) : ℕ := topRead topLane 7061 h 2415 583

theorem rough_checked {h : ℕ} (last : h<1247) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1247) :
    (∑ i∈Ico 583 604,markedBitWords (expandQuarter physical) (offset h) 545 2415 i) ≤ top h :=
  top_le (start:=7061) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal545Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint545
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-545 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal545Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 545=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint545

open Lean Elab Term in
elab "terminal545Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper545 : ℕ := terminal545Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 545 2415 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-136]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-136]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper545⟩ 545 2415 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper545 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper545⟩ 545 2415 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 136 start,harmonic i)=a) (room : 136≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 136 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 136 32=1422775158113 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 136 168, harmonic i)=1422775158113 :=
  (harmonicGroup_eq 136 32).trans part0

private theorem part1 : harmonicGroup 168 32=1110812281688 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 136 200, harmonic i)=2533587439801 :=
  append_harmonic 168 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 200 32=896243438702 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 136 232, harmonic i)=3429830878503 :=
  append_harmonic 200 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 232 32=753963054421 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 136 264, harmonic i)=4183793932924 :=
  append_harmonic 232 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 264 32=661647518006 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 136 296, harmonic i)=4845441450930 :=
  append_harmonic 264 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 296 32=593886063562 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 136 328, harmonic i)=5439327514492 :=
  append_harmonic 296 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 328 32=533960157885 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 136 360, harmonic i)=5973287672377 :=
  append_harmonic 328 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 360 32=466411958471 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 136 392, harmonic i)=6439699630848 :=
  append_harmonic 360 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 392 32=402563368626 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 136 424, harmonic i)=6842262999474 :=
  append_harmonic 392 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 424 32=350939625510 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 136 456, harmonic i)=7193202624984 :=
  append_harmonic 424 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 456 32=300275121104 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 136 488, harmonic i)=7493477746088 :=
  append_harmonic 456 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 488 32=236159863670 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 136 520, harmonic i)=7729637609758 :=
  append_harmonic 488 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 520 32=212236243353 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 136 552, harmonic i)=7941873853111 :=
  append_harmonic 520 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 552 31=185135964299 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 136 583, harmonic i)=8127009817410 :=
  append_harmonic 552 31 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 136 583,harmonic i)=8127009817410 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1242)) 38934603071+447

theorem positive_height {h : ℕ} (first : 1242≤ h) (last : h<1247) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2415/scale:ℕ):ℤ) -
      ((8127009817410+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 545 scale+37990327245 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1242
