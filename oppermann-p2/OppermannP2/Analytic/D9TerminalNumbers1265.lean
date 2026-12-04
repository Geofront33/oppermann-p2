import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1265
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff560
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1265. -/

namespace OppermannP2.D9Terminal.H1265

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1265

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff560.output

private def lowerLane : ℕ := packedLowerTail% physical, 4680
private def topLane : ℕ := packedUpperTail% physical, 7057

def rough (h : ℕ) : ℕ := roughRead lowerLane 4680 h
def top (h : ℕ) : ℕ := topRead topLane 7057 h 2460 594

theorem rough_checked {h : ℕ} (last : h<1271) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1271) :
    (∑ i∈Ico 594 615,markedBitWords (expandQuarter physical) (offset h) 560 2460 i) ≤ top h :=
  top_le (start:=7057) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal560Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint560
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-560 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal560Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 560=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint560

open Lean Elab Term in
elab "terminal560Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper560 : ℕ := terminal560Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 560 2460 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-140]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-140]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper560⟩ 560 2460 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper560 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper560⟩ 560 2460 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 140 start,harmonic i)=a) (room : 140≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 140 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 140 32=1398383525895 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 140 172, harmonic i)=1398383525895 :=
  (harmonicGroup_eq 140 32).trans part0

private theorem part1 : harmonicGroup 172 32=1088523902042 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 140 204, harmonic i)=2486907427937 :=
  append_harmonic 172 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 204 32=883495747514 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 140 236, harmonic i)=3370403175451 :=
  append_harmonic 204 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 236 32=747055573186 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 140 268, harmonic i)=4117458748637 :=
  append_harmonic 236 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 268 32=657303762768 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 140 300, harmonic i)=4774762511405 :=
  append_harmonic 268 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 300 32=591240618286 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 140 332, harmonic i)=5366003129691 :=
  append_harmonic 300 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 332 32=532807966846 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 140 364, harmonic i)=5898811096537 :=
  append_harmonic 332 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 364 32=466685668161 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 140 396, harmonic i)=6365496764698 :=
  append_harmonic 364 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 396 32=405946495176 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 140 428, harmonic i)=6771443259874 :=
  append_harmonic 396 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 428 32=352848837547 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 140 460, harmonic i)=7124292097421 :=
  append_harmonic 428 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 460 32=307085285744 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 140 492, harmonic i)=7431377383165 :=
  append_harmonic 460 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 492 32=241672309740 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 140 524, harmonic i)=7673049692905 :=
  append_harmonic 492 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 524 32=212858718490 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 140 556, harmonic i)=7885908411395 :=
  append_harmonic 524 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 556 32=193122332036 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 140 588, harmonic i)=8079030743431 :=
  append_harmonic 556 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 588 6=32008118027 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 140 594, harmonic i)=8111038861458 :=
  append_harmonic 588 6 harmonicPrefix13 (by decide) part14

theorem harmonic_exact : (∑ i∈Ico 140 594,harmonic i)=8111038861458 :=
  harmonicPrefix14

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1265)) 38042370127+454

theorem positive_height {h : ℕ} (first : 1265≤ h) (last : h<1271) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2460/scale:ℕ):ℤ) -
      ((8111038861458+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 560 scale+31292775542 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1265
