import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels829
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff336
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 829. -/

namespace OppermannP2.D9Terminal.H829

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels829

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff336.output

private def lowerLane : ℕ := packedLowerTail% physical, 5562
private def topLane : ℕ := packedUpperTail% physical, 7107

def rough (h : ℕ) : ℕ := roughRead lowerLane 5562 h
def top (h : ℕ) : ℕ := topRead topLane 7107 h 1628 386

theorem rough_checked {h : ℕ} (last : h<830) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<830) :
    (∑ i∈Ico 386 407,markedBitWords (expandQuarter physical) (offset h) 336 1628 i) ≤ top h :=
  top_le (start:=7107) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal336Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint336
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-336 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal336Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 336=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint336

open Lean Elab Term in
elab "terminal336Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper336 : ℕ := terminal336Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 336 1628 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-84]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-84]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper336⟩ 336 1628 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper336 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper336⟩ 336 1628 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 84 start,harmonic i)=a) (room : 84≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 84 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 84 32=2176652671368 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 84 116, harmonic i)=2176652671368 :=
  (harmonicGroup_eq 84 32).trans part0

private theorem part1 : harmonicGroup 116 32=1486773168399 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 84 148, harmonic i)=3663425839767 :=
  append_harmonic 116 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 148 32=1097686403921 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 84 180, harmonic i)=4761112243688 :=
  append_harmonic 148 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 180 32=877715537589 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 84 212, harmonic i)=5638827781277 :=
  append_harmonic 180 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 212 32=744779542685 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 84 244, harmonic i)=6383607323962 :=
  append_harmonic 212 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 244 32=609839971037 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 84 276, harmonic i)=6993447294999 :=
  append_harmonic 244 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 276 32=489253587867 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 84 308, harmonic i)=7482700882866 :=
  append_harmonic 276 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 308 32=373329763609 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 84 340, harmonic i)=7856030646475 :=
  append_harmonic 308 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 340 32=319061012051 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 84 372, harmonic i)=8175091658526 :=
  append_harmonic 340 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 372 14=135874057564 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 84 386, harmonic i)=8310965716090 :=
  append_harmonic 372 14 harmonicPrefix8 (by decide) part9

theorem harmonic_exact : (∑ i∈Ico 84 386,harmonic i)=8310965716090 :=
  harmonicPrefix9

def spatialLimit (h : ℕ) : ℕ := 53994803905

theorem positive_height {h : ℕ} (first : 829≤ h) (last : h<830) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 1628/scale:ℕ):ℤ) -
      ((8310965716090+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 336 scale+132917665224 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H829
