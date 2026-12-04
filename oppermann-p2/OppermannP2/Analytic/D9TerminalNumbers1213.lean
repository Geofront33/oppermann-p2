import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1213
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff533
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1213. -/

namespace OppermannP2.D9Terminal.H1213

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1213

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff533.output

private def lowerLane : ℕ := packedLowerTail% physical, 4788
private def topLane : ℕ := packedUpperTail% physical, 7065

def rough (h : ℕ) : ℕ := roughRead lowerLane 4788 h
def top (h : ℕ) : ℕ := topRead topLane 7065 h 2359 569

theorem rough_checked {h : ℕ} (last : h<1217) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1217) :
    (∑ i∈Ico 569 590,markedBitWords (expandQuarter physical) (offset h) 533 2359 i) ≤ top h :=
  top_le (start:=7065) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal533Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint533
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-533 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal533Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 533=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint533

open Lean Elab Term in
elab "terminal533Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper533 : ℕ := terminal533Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 533 2359 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-133]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-133]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper533⟩ 533 2359 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper533 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper533⟩ 533 2359 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 133 start,harmonic i)=a) (room : 133≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 133 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 133 32=1450885344681 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 133 165, harmonic i)=1450885344681 :=
  (harmonicGroup_eq 133 32).trans part0

private theorem part1 : harmonicGroup 165 32=1127635051950 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 133 197, harmonic i)=2578520396631 :=
  append_harmonic 165 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 197 32=907487120928 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 133 229, harmonic i)=3486007517559 :=
  append_harmonic 197 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 229 32=763070339426 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 133 261, harmonic i)=4249077856985 :=
  append_harmonic 229 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 261 32=669553429500 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 133 293, harmonic i)=4918631286485 :=
  append_harmonic 261 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 293 32=600877420450 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 133 325, harmonic i)=5519508706935 :=
  append_harmonic 293 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 325 32=537765614172 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 133 357, harmonic i)=6057274321107 :=
  append_harmonic 325 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 357 32=467236990699 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 133 389, harmonic i)=6524511311806 :=
  append_harmonic 357 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 389 32=402406796761 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 133 421, harmonic i)=6926918108567 :=
  append_harmonic 389 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 421 32=351278924163 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 133 453, harmonic i)=7278197032730 :=
  append_harmonic 421 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 453 32=289725673822 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 133 485, harmonic i)=7567922706552 :=
  append_harmonic 453 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 485 32=232628243143 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 133 517, harmonic i)=7800550949695 :=
  append_harmonic 485 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 517 32=212540825691 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 133 549, harmonic i)=8013091775386 :=
  append_harmonic 517 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 549 20=121445051225 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 133 569, harmonic i)=8134536826611 :=
  append_harmonic 549 20 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 133 569,harmonic i)=8134536826611 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1213)) 41888983789+436

theorem positive_height {h : ℕ} (first : 1213≤ h) (last : h<1217) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2359/scale:ℕ):ℤ) -
      ((8134536826611+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 533 scale+37037397916 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1213
