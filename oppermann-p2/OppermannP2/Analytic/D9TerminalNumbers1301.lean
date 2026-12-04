import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1301
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff524
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1301. -/

namespace OppermannP2.D9Terminal.H1301

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1301

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff524.output

private def lowerLane : ℕ := packedLowerTail% physical, 4608
private def topLane : ℕ := packedUpperTail% physical, 7089

def rough (h : ℕ) : ℕ := roughRead lowerLane 4608 h
def top (h : ℕ) : ℕ := topRead topLane 7089 h 2562 620

theorem rough_checked {h : ℕ} (last : h<1307) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1307) :
    (∑ i∈Ico 620 641,markedBitWords (expandQuarter physical) (offset h) 524 2562 i) ≤ top h :=
  top_le (start:=7089) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal524Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint524
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-524 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal524Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 524=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint524

open Lean Elab Term in
elab "terminal524Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper524 : ℕ := terminal524Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 524 2562 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-131]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-131]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper524⟩ 524 2562 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper524 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper524⟩ 524 2562 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 131 start,harmonic i)=a) (room : 131≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 131 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 131 32=1501727483122 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 131 163, harmonic i)=1501727483122 :=
  (harmonicGroup_eq 131 32).trans part0

private theorem part1 : harmonicGroup 163 32=1156242173800 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 131 195, harmonic i)=2657969656922 :=
  append_harmonic 163 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 195 32=919389036521 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 131 227, harmonic i)=3577358693443 :=
  append_harmonic 195 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 227 32=754557220597 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 131 259, harmonic i)=4331915914040 :=
  append_harmonic 227 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 259 32=637638843326 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 131 291, harmonic i)=4969554757366 :=
  append_harmonic 259 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 291 32=558359949018 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 131 323, harmonic i)=5527914706384 :=
  append_harmonic 291 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 323 32=506077104075 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 131 355, harmonic i)=6033991810459 :=
  append_harmonic 323 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 355 32=454486138998 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 131 387, harmonic i)=6488477949457 :=
  append_harmonic 355 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 387 32=399350445816 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 131 419, harmonic i)=6887828395273 :=
  append_harmonic 387 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 419 32=349418152535 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 131 451, harmonic i)=7237246547808 :=
  append_harmonic 419 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 451 32=309709401002 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 131 483, harmonic i)=7546955948810 :=
  append_harmonic 451 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 483 32=263895046673 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 131 515, harmonic i)=7810850995483 :=
  append_harmonic 483 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 515 32=213164814151 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 131 547, harmonic i)=8024015809634 :=
  append_harmonic 515 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 547 32=199276798576 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 131 579, harmonic i)=8223292608210 :=
  append_harmonic 547 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 579 32=194959995092 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 131 611, harmonic i)=8418252603302 :=
  append_harmonic 579 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 611 9=53491662981 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 131 620, harmonic i)=8471744266283 :=
  append_harmonic 611 9 harmonicPrefix14 (by decide) part15

theorem harmonic_exact : (∑ i∈Ico 131 620,harmonic i)=8471744266283 :=
  harmonicPrefix15

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1301)) 73887268381+489

theorem positive_height {h : ℕ} (first : 1301≤ h) (last : h<1307) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2562/scale:ℕ):ℤ) -
      ((8471744266283+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 524 scale+138962089866 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1301
