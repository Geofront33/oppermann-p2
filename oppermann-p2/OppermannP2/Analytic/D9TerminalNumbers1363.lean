import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1363
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff551
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1363. -/

namespace OppermannP2.D9Terminal.H1363

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1363

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff551.output

private def lowerLane : ℕ := packedLowerTail% physical, 4480
private def topLane : ℕ := packedUpperTail% physical, 7093

def rough (h : ℕ) : ℕ := roughRead lowerLane 4480 h
def top (h : ℕ) : ℕ := topRead topLane 7093 h 2694 653

theorem rough_checked {h : ℕ} (last : h<1371) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1371) :
    (∑ i∈Ico 653 674,markedBitWords (expandQuarter physical) (offset h) 551 2694 i) ≤ top h :=
  top_le (start:=7093) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal551Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint551
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-551 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal551Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 551=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint551

open Lean Elab Term in
elab "terminal551Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper551 : ℕ := terminal551Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 551 2694 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-137]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-137]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper551⟩ 551 2694 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper551 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper551⟩ 551 2694 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 137 start,harmonic i)=a) (room : 137≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 137 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 137 32=1407648380547 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 137 169, harmonic i)=1407648380547 :=
  (harmonicGroup_eq 137 32).trans part0

private theorem part1 : harmonicGroup 169 32=1125416206105 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 137 201, harmonic i)=2533064586652 :=
  append_harmonic 169 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 201 32=902211000410 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 137 233, harmonic i)=3435275587062 :=
  append_harmonic 201 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 233 32=745018420276 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 137 265, harmonic i)=4180294007338 :=
  append_harmonic 233 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 265 32=631463041742 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 137 297, harmonic i)=4811757049080 :=
  append_harmonic 265 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 297 32=551827419232 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 137 329, harmonic i)=5363584468312 :=
  append_harmonic 297 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 329 32=499010823693 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 137 361, harmonic i)=5862595292005 :=
  append_harmonic 329 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 361 32=454205895289 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 137 393, harmonic i)=6316801187294 :=
  append_harmonic 361 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 393 32=402389539419 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 137 425, harmonic i)=6719190726713 :=
  append_harmonic 393 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 425 32=355486475206 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 137 457, harmonic i)=7074677201919 :=
  append_harmonic 425 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 457 32=312873255982 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 137 489, harmonic i)=7387550457901 :=
  append_harmonic 457 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 489 32=282786095868 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 137 521, harmonic i)=7670336553769 :=
  append_harmonic 489 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 521 32=232930760687 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 137 553, harmonic i)=7903267314456 :=
  append_harmonic 521 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 553 32=199441668272 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 137 585, harmonic i)=8102708982728 :=
  append_harmonic 553 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 585 32=194445222219 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 137 617, harmonic i)=8297154204947 :=
  append_harmonic 585 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 617 32=192009309630 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 137 649, harmonic i)=8489163514577 :=
  append_harmonic 617 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 649 4=24370267416 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 137 653, harmonic i)=8513533781993 :=
  append_harmonic 649 4 harmonicPrefix15 (by decide) part16

theorem harmonic_exact : (∑ i∈Ico 137 653,harmonic i)=8513533781993 :=
  harmonicPrefix16

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1363)) 86522746996+516

theorem positive_height {h : ℕ} (first : 1363≤ h) (last : h<1371) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2694/scale:ℕ):ℤ) -
      ((8513533781993+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 551 scale+131447101540 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1363
