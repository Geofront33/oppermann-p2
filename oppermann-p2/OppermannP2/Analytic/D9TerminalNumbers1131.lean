import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels1131
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff457
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1131. -/

namespace OppermannP2.D9Terminal.H1131

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1131

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff457.output

private def lowerLane : ℕ := packedLowerTail% physical, 4938
private def topLane : ℕ := packedUpperTail% physical, 7087

def rough (h : ℕ) : ℕ := roughRead lowerLane 4938 h
def top (h : ℕ) : ℕ := topRead topLane 7087 h 2230 537

theorem rough_checked {h : ℕ} (last : h<1142) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1142) :
    (∑ i∈Ico 537 558,markedBitWords (expandQuarter physical) (offset h) 457 2230 i) ≤ top h :=
  top_le (start:=7087) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal457Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint457
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-457 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal457Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 457=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint457

open Lean Elab Term in
elab "terminal457Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper457 : ℕ := terminal457Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 457 2230 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-114]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-114]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper457⟩ 457 2230 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper457 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper457⟩ 457 2230 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 114 start,harmonic i)=a) (room : 114≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 114 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 114 32=1674686042025 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 114 146, harmonic i)=1674686042025 :=
  (harmonicGroup_eq 114 32).trans part0

private theorem part1 : harmonicGroup 146 32=1257720498879 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 114 178, harmonic i)=2932406540904 :=
  append_harmonic 146 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 178 32=975448912964 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 114 210, harmonic i)=3907855453868 :=
  append_harmonic 178 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 210 32=786082241825 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 114 242, harmonic i)=4693937695693 :=
  append_harmonic 210 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 242 32=658632785842 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 114 274, harmonic i)=5352570481535 :=
  append_harmonic 242 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 274 32=579523753558 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 114 306, harmonic i)=5932094235093 :=
  append_harmonic 274 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 306 32=511826264798 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 114 338, harmonic i)=6443920499891 :=
  append_harmonic 306 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 338 32=440574817766 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 114 370, harmonic i)=6884495317657 :=
  append_harmonic 338 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 370 32=376130633999 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 114 402, harmonic i)=7260625951656 :=
  append_harmonic 370 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 402 32=315423276845 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 114 434, harmonic i)=7576049228501 :=
  append_harmonic 402 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 434 32=254723636763 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 114 466, harmonic i)=7830772865264 :=
  append_harmonic 434 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 466 32=225159050105 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 114 498, harmonic i)=8055931915369 :=
  append_harmonic 466 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 498 32=214459241233 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 114 530, harmonic i)=8270391156602 :=
  append_harmonic 498 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 530 7=45561548359 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 114 537, harmonic i)=8315952704961 :=
  append_harmonic 530 7 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 114 537,harmonic i)=8315952704961 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := 86877730654

theorem positive_height {h : ℕ} (first : 1131≤ h) (last : h<1142) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2230/scale:ℕ):ℤ) -
      ((8315952704961+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 457 scale+129775922369 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1131
