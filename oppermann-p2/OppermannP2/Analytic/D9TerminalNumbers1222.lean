import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1222
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff537
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1222. -/

namespace OppermannP2.D9Terminal.H1222

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1222

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff537.output

private def lowerLane : ℕ := packedLowerTail% physical, 4768
private def topLane : ℕ := packedUpperTail% physical, 7061

def rough (h : ℕ) : ℕ := roughRead lowerLane 4768 h
def top (h : ℕ) : ℕ := topRead topLane 7061 h 2376 573

theorem rough_checked {h : ℕ} (last : h<1227) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1227) :
    (∑ i∈Ico 573 594,markedBitWords (expandQuarter physical) (offset h) 537 2376 i) ≤ top h :=
  top_le (start:=7061) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal537Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint537
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-537 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal537Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 537=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint537

open Lean Elab Term in
elab "terminal537Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper537 : ℕ := terminal537Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 537 2376 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-134]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-134]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper537⟩ 537 2376 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper537 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper537⟩ 537 2376 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 134 start,harmonic i)=a) (room : 134≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 134 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 134 32=1441139258424 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 134 166, harmonic i)=1441139258424 :=
  (harmonicGroup_eq 134 32).trans part0

private theorem part1 : harmonicGroup 166 32=1121797080590 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 134 198, harmonic i)=2562936339014 :=
  append_harmonic 166 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 198 32=903512988569 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 134 230, harmonic i)=3466449327583 :=
  append_harmonic 198 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 230 32=760700610752 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 134 262, harmonic i)=4227149938335 :=
  append_harmonic 230 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 262 32=667784923011 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 134 294, harmonic i)=4894934861346 :=
  append_harmonic 262 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 294 32=598848525191 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 134 326, harmonic i)=5493783386537 :=
  append_harmonic 294 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 326 32=536687936371 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 134 358, harmonic i)=6030471322908 :=
  append_harmonic 326 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 358 32=466838680486 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 134 390, harmonic i)=6497310003394 :=
  append_harmonic 358 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 390 32=402122746039 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 134 422, harmonic i)=6899432749433 :=
  append_harmonic 390 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 422 32=351233657308 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 134 454, harmonic i)=7250666406741 :=
  append_harmonic 422 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 454 32=293013218209 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 134 486, harmonic i)=7543679624950 :=
  append_harmonic 454 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 486 32=233264335430 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 134 518, harmonic i)=7776943960380 :=
  append_harmonic 486 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 518 32=213102686167 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 134 550, harmonic i)=7990046646547 :=
  append_harmonic 518 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 550 23=138351751597 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 134 573, harmonic i)=8128398398144 :=
  append_harmonic 550 23 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 134 573,harmonic i)=8128398398144 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1222)) 39236183565+439

theorem positive_height {h : ℕ} (first : 1222≤ h) (last : h<1227) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2376/scale:ℕ):ℤ) -
      ((8128398398144+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 537 scale+36868545018 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1222
