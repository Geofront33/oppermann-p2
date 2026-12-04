import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1259
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff552
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1259. -/

namespace OppermannP2.D9Terminal.H1259

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1259

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff552.output

private def lowerLane : ℕ := packedLowerTail% physical, 4692
private def topLane : ℕ := packedUpperTail% physical, 7057

def rough (h : ℕ) : ℕ := roughRead lowerLane 4692 h
def top (h : ℕ) : ℕ := topRead topLane 7057 h 2448 591

theorem rough_checked {h : ℕ} (last : h<1265) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1265) :
    (∑ i∈Ico 591 612,markedBitWords (expandQuarter physical) (offset h) 552 2448 i) ≤ top h :=
  top_le (start:=7057) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal552Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint552
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-552 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal552Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 552=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint552

open Lean Elab Term in
elab "terminal552Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper552 : ℕ := terminal552Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 552 2448 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-138]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-138]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper552⟩ 552 2448 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper552 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper552⟩ 552 2448 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 138 start,harmonic i)=a) (room : 138≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 138 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 138 32=1416647049489 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 138 170, harmonic i)=1416647049489 :=
  (harmonicGroup_eq 138 32).trans part0

private theorem part1 : harmonicGroup 170 32=1099163395606 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 138 202, harmonic i)=2515810445095 :=
  append_harmonic 170 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 202 32=888686698343 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 138 234, harmonic i)=3404497143438 :=
  append_harmonic 202 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 234 32=748142828959 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 138 266, harmonic i)=4152639972397 :=
  append_harmonic 234 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 266 32=655465695105 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 138 298, harmonic i)=4808105667502 :=
  append_harmonic 266 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 298 32=589455543285 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 138 330, harmonic i)=5397561210787 :=
  append_harmonic 298 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 330 32=530720982466 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 138 362, harmonic i)=5928282193253 :=
  append_harmonic 330 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 362 32=464877480740 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 138 394, harmonic i)=6393159673993 :=
  append_harmonic 362 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 394 32=403278744896 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 138 426, harmonic i)=6796438418889 :=
  append_harmonic 394 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 426 32=350272124487 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 138 458, harmonic i)=7146710543376 :=
  append_harmonic 426 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 458 32=305384981832 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 138 490, harmonic i)=7452095525208 :=
  append_harmonic 458 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 490 32=239615209026 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 138 522, harmonic i)=7691710734234 :=
  append_harmonic 490 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 522 32=211141055587 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 138 554, harmonic i)=7902851789821 :=
  append_harmonic 522 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 554 32=192069484041 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 138 586, harmonic i)=8094921273862 :=
  append_harmonic 554 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 586 5=26717037332 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 138 591, harmonic i)=8121638311194 :=
  append_harmonic 586 5 harmonicPrefix13 (by decide) part14

theorem harmonic_exact : (∑ i∈Ico 138 591,harmonic i)=8121638311194 :=
  harmonicPrefix14

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1259)) 39175869961+453

theorem positive_height {h : ℕ} (first : 1259≤ h) (last : h<1265) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2448/scale:ℕ):ℤ) -
      ((8121638311194+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 552 scale+38555952707 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1259
