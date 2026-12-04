import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1625
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff657
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1625. -/

namespace OppermannP2.D9Terminal.H1625

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1625

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff657.output

private def lowerLane : ℕ := packedLowerTail% physical, 3938
private def topLane : ℕ := packedUpperTail% physical, 7075

def rough (h : ℕ) : ℕ := roughRead lowerLane 3938 h
def top (h : ℕ) : ℕ := topRead topLane 7075 h 3218 784

theorem rough_checked {h : ℕ} (last : h<1642) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1642) :
    (∑ i∈Ico 784 805,markedBitWords (expandQuarter physical) (offset h) 657 3218 i) ≤ top h :=
  top_le (start:=7075) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal657Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint657
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-657 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal657Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 657=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint657

open Lean Elab Term in
elab "terminal657Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper657 : ℕ := terminal657Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 657 3218 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-164]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-164]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper657⟩ 657 3218 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper657 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper657⟩ 657 3218 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 164 start,harmonic i)=a) (room : 164≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 164 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 164 32=1221522536709 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 164 196, harmonic i)=1221522536709 :=
  (harmonicGroup_eq 164 32).trans part0

private theorem part1 : harmonicGroup 196 32=994990454587 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 164 228, harmonic i)=2216512991296 :=
  append_harmonic 196 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 228 32=820402975139 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 164 260, harmonic i)=3036915966435 :=
  append_harmonic 228 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 260 32=690074314447 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 164 292, harmonic i)=3726990280882 :=
  append_harmonic 260 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 292 32=591648464427 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 164 324, harmonic i)=4318638745309 :=
  append_harmonic 292 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 324 32=516704378010 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 164 356, harmonic i)=4835343123319 :=
  append_harmonic 324 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 356 32=460362652592 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 164 388, harmonic i)=5295705775911 :=
  append_harmonic 356 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 388 32=421024456575 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 164 420, harmonic i)=5716730232486 :=
  append_harmonic 388 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 420 32=390825055399 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 164 452, harmonic i)=6107555287885 :=
  append_harmonic 420 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 452 32=357015598174 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 164 484, harmonic i)=6464570886059 :=
  append_harmonic 452 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 484 32=322121950497 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 164 516, harmonic i)=6786692836556 :=
  append_harmonic 484 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 516 32=289835399786 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 164 548, harmonic i)=7076528236342 :=
  append_harmonic 516 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 548 32=259874310338 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 164 580, harmonic i)=7336402546680 :=
  append_harmonic 548 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 580 32=240672874303 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 164 612, harmonic i)=7577075420983 :=
  append_harmonic 580 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 612 32=207774641970 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 164 644, harmonic i)=7784850062953 :=
  append_harmonic 612 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 644 32=173442009118 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 164 676, harmonic i)=7958292072071 :=
  append_harmonic 644 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 676 32=161598699576 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 164 708, harmonic i)=8119890771647 :=
  append_harmonic 676 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 708 32=157696280255 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 164 740, harmonic i)=8277587051902 :=
  append_harmonic 708 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 740 32=155855285684 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 164 772, harmonic i)=8433442337586 :=
  append_harmonic 740 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 772 12=59270420756 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 164 784, harmonic i)=8492712758342 :=
  append_harmonic 772 12 harmonicPrefix18 (by decide) part19

theorem harmonic_exact : (∑ i∈Ico 164 784,harmonic i)=8492712758342 :=
  harmonicPrefix19

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1625)) 121081884224+620

theorem positive_height {h : ℕ} (first : 1625≤ h) (last : h<1642) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3218/scale:ℕ):ℤ) -
      ((8492712758342+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 657 scale+130731048071 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1625
