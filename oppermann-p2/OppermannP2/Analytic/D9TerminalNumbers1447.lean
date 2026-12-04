import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1447
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff580
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1447. -/

namespace OppermannP2.D9Terminal.H1447

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1447

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff580.output

private def lowerLane : ℕ := packedLowerTail% physical, 4314
private def topLane : ℕ := packedUpperTail% physical, 7071

def rough (h : ℕ) : ℕ := roughRead lowerLane 4314 h
def top (h : ℕ) : ℕ := topRead topLane 7071 h 2838 689

theorem rough_checked {h : ℕ} (last : h<1454) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1454) :
    (∑ i∈Ico 689 710,markedBitWords (expandQuarter physical) (offset h) 580 2838 i) ≤ top h :=
  top_le (start:=7071) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal580Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint580
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-580 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal580Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 580=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint580

open Lean Elab Term in
elab "terminal580Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper580 : ℕ := terminal580Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 580 2838 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-145]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-145]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper580⟩ 580 2838 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper580 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper580⟩ 580 2838 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 145 start,harmonic i)=a) (room : 145≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 145 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 145 32=1372556170165 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 145 177, harmonic i)=1372556170165 :=
  (harmonicGroup_eq 145 32).trans part0

private theorem part1 : harmonicGroup 177 32=1080507392663 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 145 209, harmonic i)=2453063562828 :=
  append_harmonic 177 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 209 32=873078907364 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 145 241, harmonic i)=3326142470192 :=
  append_harmonic 209 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 241 32=723760917025 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 145 273, harmonic i)=4049903387217 :=
  append_harmonic 241 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 273 32=613234592812 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 145 305, harmonic i)=4663137980029 :=
  append_harmonic 273 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 305 32=532139651525 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 145 337, harmonic i)=5195277631554 :=
  append_harmonic 305 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 337 32=476382188523 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 145 369, harmonic i)=5671659820077 :=
  append_harmonic 337 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 369 32=436582427790 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 145 401, harmonic i)=6108242247867 :=
  append_harmonic 369 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 401 32=393329563165 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 145 433, harmonic i)=6501571811032 :=
  append_harmonic 401 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 433 32=349579812629 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 145 465, harmonic i)=6851151623661 :=
  append_harmonic 433 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 465 32=309365628999 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 145 497, harmonic i)=7160517252660 :=
  append_harmonic 465 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 497 32=275413233892 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 145 529, harmonic i)=7435930486552 :=
  append_harmonic 497 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 529 32=246521317594 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 145 561, harmonic i)=7682451804146 :=
  append_harmonic 529 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 561 32=200964852789 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 145 593, harmonic i)=7883416656935 :=
  append_harmonic 561 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 593 32=175040526119 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 145 625, harmonic i)=8058457183054 :=
  append_harmonic 593 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 625 32=165032130369 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 145 657, harmonic i)=8223489313423 :=
  append_harmonic 625 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 657 32=153018817790 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 145 689, harmonic i)=8376508131213 :=
  append_harmonic 657 32 harmonicPrefix15 (by decide) part16

theorem harmonic_exact : (∑ i∈Ico 145 689,harmonic i)=8376508131213 :=
  harmonicPrefix16

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1447)) 88097662810+544

theorem positive_height {h : ℕ} (first : 1447≤ h) (last : h<1454) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2838/scale:ℕ):ℤ) -
      ((8376508131213+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 580 scale+148922229667 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1447
