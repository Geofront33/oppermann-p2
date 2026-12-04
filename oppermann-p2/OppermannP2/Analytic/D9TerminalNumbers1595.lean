import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1595
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff638
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1595. -/

namespace OppermannP2.D9Terminal.H1595

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1595

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff638.output

private def lowerLane : ℕ := packedLowerTail% physical, 4018
private def topLane : ℕ := packedUpperTail% physical, 7063

def rough (h : ℕ) : ℕ := roughRead lowerLane 4018 h
def top (h : ℕ) : ℕ := topRead topLane 7063 h 3128 761

theorem rough_checked {h : ℕ} (last : h<1602) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1602) :
    (∑ i∈Ico 761 782,markedBitWords (expandQuarter physical) (offset h) 638 3128 i) ≤ top h :=
  top_le (start:=7063) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal638Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint638
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-638 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal638Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 638=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint638

open Lean Elab Term in
elab "terminal638Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper638 : ℕ := terminal638Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 638 3128 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-159]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-159]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper638⟩ 638 3128 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper638 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper638⟩ 638 3128 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 159 start,harmonic i)=a) (room : 159≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 159 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 159 32=1244019600481 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 159 191, harmonic i)=1244019600481 :=
  (harmonicGroup_eq 159 32).trans part0

private theorem part1 : harmonicGroup 191 32=1016080547437 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 159 223, harmonic i)=2260100147918 :=
  append_harmonic 191 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 223 32=833616459141 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 159 255, harmonic i)=3093716607059 :=
  append_harmonic 223 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 255 32=697727196332 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 159 287, harmonic i)=3791443803391 :=
  append_harmonic 255 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 287 32=595508715077 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 159 319, harmonic i)=4386952518468 :=
  append_harmonic 287 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 319 32=517464982448 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 159 351, harmonic i)=4904417500916 :=
  append_harmonic 319 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 351 32=459330521720 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 159 383, harmonic i)=5363748022636 :=
  append_harmonic 351 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 383 32=418908131277 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 159 415, harmonic i)=5782656153913 :=
  append_harmonic 383 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 415 32=387203899178 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 159 447, harmonic i)=6169860053091 :=
  append_harmonic 415 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 447 32=351402576421 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 159 479, harmonic i)=6521262629512 :=
  append_harmonic 447 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 479 32=315645670493 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 159 511, harmonic i)=6836908300005 :=
  append_harmonic 479 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 511 32=282243548721 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 159 543, harmonic i)=7119151848726 :=
  append_harmonic 511 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 543 32=252233608059 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 159 575, harmonic i)=7371385456785 :=
  append_harmonic 543 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 575 32=230985227214 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 159 607, harmonic i)=7602370683999 :=
  append_harmonic 575 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 607 32=194563588213 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 159 639, harmonic i)=7796934272212 :=
  append_harmonic 607 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 639 32=161942873105 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 159 671, harmonic i)=7958877145317 :=
  append_harmonic 639 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 671 32=152068830367 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 159 703, harmonic i)=8110945975684 :=
  append_harmonic 671 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 703 32=143016024775 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 159 735, harmonic i)=8253962000459 :=
  append_harmonic 703 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 735 26=104991715443 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 159 761, harmonic i)=8358953715902 :=
  append_harmonic 735 26 harmonicPrefix17 (by decide) part18

theorem harmonic_exact : (∑ i∈Ico 159 761,harmonic i)=8358953715902 :=
  harmonicPrefix18

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1595)) 83351274419+602

theorem positive_height {h : ℕ} (first : 1595≤ h) (last : h<1602) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3128/scale:ℕ):ℤ) -
      ((8358953715902+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 638 scale+152708212042 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1595
