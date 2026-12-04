import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1602
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff647
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1602. -/

namespace OppermannP2.D9Terminal.H1602

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1602

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff647.output

private def lowerLane : ℕ := packedLowerTail% physical, 3986
private def topLane : ℕ := packedUpperTail% physical, 7075

def rough (h : ℕ) : ℕ := roughRead lowerLane 3986 h
def top (h : ℕ) : ℕ := topRead topLane 7075 h 3172 772

theorem rough_checked {h : ℕ} (last : h<1618) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1618) :
    (∑ i∈Ico 772 793,markedBitWords (expandQuarter physical) (offset h) 647 3172 i) ≤ top h :=
  top_le (start:=7075) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal647Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint647
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-647 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal647Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 647=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint647

open Lean Elab Term in
elab "terminal647Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper647 : ℕ := terminal647Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 647 3172 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-161]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-161]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper647⟩ 647 3172 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper647 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper647⟩ 647 3172 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 161 start,harmonic i)=a) (room : 161≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 161 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 161 32=1221329412929 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 161 193, harmonic i)=1221329412929 :=
  (harmonicGroup_eq 161 32).trans part0

private theorem part1 : harmonicGroup 193 32=1009302351135 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 161 225, harmonic i)=2230631764064 :=
  append_harmonic 193 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 225 32=829999277902 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 161 257, harmonic i)=3060631041966 :=
  append_harmonic 225 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 257 32=696703652769 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 161 289, harmonic i)=3757334694735 :=
  append_harmonic 257 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 289 32=596520396159 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 161 321, harmonic i)=4353855090894 :=
  append_harmonic 289 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 321 32=520324302883 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 161 353, harmonic i)=4874179393777 :=
  append_harmonic 321 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 353 32=463899486124 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 161 385, harmonic i)=5338078879901 :=
  append_harmonic 353 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 385 32=424516805526 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 161 417, harmonic i)=5762595685427 :=
  append_harmonic 385 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 417 32=393798635873 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 161 449, harmonic i)=6156394321300 :=
  append_harmonic 417 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 449 32=357909412343 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 161 481, harmonic i)=6514303733643 :=
  append_harmonic 449 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 481 32=322626392342 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 161 513, harmonic i)=6836930125985 :=
  append_harmonic 481 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 513 32=289686531321 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 161 545, harmonic i)=7126616657306 :=
  append_harmonic 513 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 545 32=259876023397 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 161 577, harmonic i)=7386492680703 :=
  append_harmonic 545 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 577 32=239650539704 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 161 609, harmonic i)=7626143220407 :=
  append_harmonic 577 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 609 32=203766354379 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 161 641, harmonic i)=7829909574786 :=
  append_harmonic 609 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 641 32=171293164196 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 161 673, harmonic i)=8001202738982 :=
  append_harmonic 641 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 673 32=163417974435 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 161 705, harmonic i)=8164620713417 :=
  append_harmonic 673 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 705 32=159687396471 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 161 737, harmonic i)=8324308109888 :=
  append_harmonic 705 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 737 32=157482672534 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 161 769, harmonic i)=8481790782422 :=
  append_harmonic 737 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 769 3=15483594588 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 161 772, harmonic i)=8497274377010 :=
  append_harmonic 769 3 harmonicPrefix18 (by decide) part19

theorem harmonic_exact : (∑ i∈Ico 161 772,harmonic i)=8497274377010 :=
  harmonicPrefix19

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1602)) 108120580600+611

theorem positive_height {h : ℕ} (first : 1602≤ h) (last : h<1618) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3172/scale:ℕ):ℤ) -
      ((8497274377010+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 647 scale+132515426586 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1602
