import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels1085
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff438
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1085. -/

namespace OppermannP2.D9Terminal.H1085

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1085

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff438.output

private def lowerLane : ℕ := packedLowerTail% physical, 5034
private def topLane : ℕ := packedUpperTail% physical, 7091

def rough (h : ℕ) : ℕ := roughRead lowerLane 5034 h
def top (h : ℕ) : ℕ := topRead topLane 7091 h 2138 514

theorem rough_checked {h : ℕ} (last : h<1094) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1094) :
    (∑ i∈Ico 514 535,markedBitWords (expandQuarter physical) (offset h) 438 2138 i) ≤ top h :=
  top_le (start:=7091) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal438Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint438
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-438 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal438Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 438=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint438

open Lean Elab Term in
elab "terminal438Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper438 : ℕ := terminal438Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 438 2138 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-109]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-109]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper438⟩ 438 2138 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper438 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper438⟩ 438 2138 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 109 start,harmonic i)=a) (room : 109≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 109 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 109 32=1724737210947 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 109 141, harmonic i)=1724737210947 :=
  (harmonicGroup_eq 109 32).trans part0

private theorem part1 : harmonicGroup 141 32=1292704200613 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 109 173, harmonic i)=3017441411560 :=
  append_harmonic 141 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 173 32=994987573409 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 109 205, harmonic i)=4012428984969 :=
  append_harmonic 173 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 205 32=797927367035 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 109 237, harmonic i)=4810356352004 :=
  append_harmonic 205 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 237 32=668796814802 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 109 269, harmonic i)=5479153166806 :=
  append_harmonic 237 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 269 32=589453641772 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 109 301, harmonic i)=6068606808578 :=
  append_harmonic 269 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 301 32=513136903148 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 109 333, harmonic i)=6581743711726 :=
  append_harmonic 301 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 333 32=437870236242 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 109 365, harmonic i)=7019613947968 :=
  append_harmonic 333 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 365 32=369560213286 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 109 397, harmonic i)=7389174161254 :=
  append_harmonic 365 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 397 32=304035593114 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 109 429, harmonic i)=7693209754368 :=
  append_harmonic 397 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 429 32=245810186682 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 109 461, harmonic i)=7939019941050 :=
  append_harmonic 429 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 461 32=229245825496 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 109 493, harmonic i)=8168265766546 :=
  append_harmonic 461 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 493 21=144443523562 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 109 514, harmonic i)=8312709290108 :=
  append_harmonic 493 21 harmonicPrefix11 (by decide) part12

theorem harmonic_exact : (∑ i∈Ico 109 514,harmonic i)=8312709290108 :=
  harmonicPrefix12

def spatialLimit (h : ℕ) : ℕ := 90256620705

theorem positive_height {h : ℕ} (first : 1085≤ h) (last : h<1094) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2138/scale:ℕ):ℤ) -
      ((8312709290108+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 438 scale+131465239785 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1085
