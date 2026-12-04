import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1237
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff543
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1237. -/

namespace OppermannP2.D9Terminal.H1237

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1237

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff543.output

private def lowerLane : ℕ := packedLowerTail% physical, 4738
private def topLane : ℕ := packedUpperTail% physical, 7063

def rough (h : ℕ) : ℕ := roughRead lowerLane 4738 h
def top (h : ℕ) : ℕ := topRead topLane 7063 h 2406 581

theorem rough_checked {h : ℕ} (last : h<1242) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1242) :
    (∑ i∈Ico 581 602,markedBitWords (expandQuarter physical) (offset h) 543 2406 i) ≤ top h :=
  top_le (start:=7063) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal543Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint543
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-543 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal543Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 543=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint543

open Lean Elab Term in
elab "terminal543Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper543 : ℕ := terminal543Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 543 2406 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-135]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-135]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper543⟩ 543 2406 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper543 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper543⟩ 543 2406 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 135 start,harmonic i)=a) (room : 135≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 135 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 135 32=1407771182337 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 135 167, harmonic i)=1407771182337 :=
  (harmonicGroup_eq 135 32).trans part0

private theorem part1 : harmonicGroup 167 32=1117865731410 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 135 199, harmonic i)=2525636913747 :=
  append_harmonic 167 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 199 32=901658061804 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 135 231, harmonic i)=3427294975551 :=
  append_harmonic 199 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 231 32=757597361465 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 135 263, harmonic i)=4184892337016 :=
  append_harmonic 231 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 263 32=663711825762 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 135 295, harmonic i)=4848604162778 :=
  append_harmonic 263 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 295 32=596059158578 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 135 327, harmonic i)=5444663321356 :=
  append_harmonic 295 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 327 32=535657456157 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 135 359, harmonic i)=5980320777513 :=
  append_harmonic 327 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 359 32=466751390400 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 135 391, harmonic i)=6447072167913 :=
  append_harmonic 359 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 391 32=403906814538 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 135 423, harmonic i)=6850978982451 :=
  append_harmonic 391 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 423 32=351708068782 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 135 455, harmonic i)=7202687051233 :=
  append_harmonic 423 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 455 32=299967154476 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 135 487, harmonic i)=7502654205709 :=
  append_harmonic 455 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 487 32=236280671021 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 135 519, harmonic i)=7738934876730 :=
  append_harmonic 487 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 519 32=212423192013 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 135 551, harmonic i)=7951358068743 :=
  append_harmonic 519 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 551 30=180234396870 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 135 581, harmonic i)=8131592465613 :=
  append_harmonic 551 30 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 135 581,harmonic i)=8131592465613 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1237)) 42484406070+446

theorem positive_height {h : ℕ} (first : 1237≤ h) (last : h<1242) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2406/scale:ℕ):ℤ) -
      ((8131592465613+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 543 scale+37685920845 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1237
