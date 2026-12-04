import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1550
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff621
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1550. -/

namespace OppermannP2.D9Terminal.H1550

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1550

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff621.output

private def lowerLane : ℕ := packedLowerTail% physical, 4106
private def topLane : ℕ := packedUpperTail% physical, 7063

def rough (h : ℕ) : ℕ := roughRead lowerLane 4106 h
def top (h : ℕ) : ℕ := topRead topLane 7063 h 3040 739

theorem rough_checked {h : ℕ} (last : h<1558) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1558) :
    (∑ i∈Ico 739 760,markedBitWords (expandQuarter physical) (offset h) 621 3040 i) ≤ top h :=
  top_le (start:=7063) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal621Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint621
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-621 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal621Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 621=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint621

open Lean Elab Term in
elab "terminal621Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper621 : ℕ := terminal621Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 621 3040 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-155]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-155]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper621⟩ 621 3040 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper621 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper621⟩ 621 3040 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 155 start,harmonic i)=a) (room : 155≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 155 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 155 32=1283192318553 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 155 187, harmonic i)=1283192318553 :=
  (harmonicGroup_eq 155 32).trans part0

private theorem part1 : harmonicGroup 187 32=1033374735276 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 155 219, harmonic i)=2316567053829 :=
  append_harmonic 187 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 219 32=844090710609 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 155 251, harmonic i)=3160657764438 :=
  append_harmonic 219 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 251 32=704538725564 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 155 283, harmonic i)=3865196490002 :=
  append_harmonic 251 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 283 32=600209314273 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 155 315, harmonic i)=4465405804275 :=
  append_harmonic 283 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 315 32=521345833066 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 155 347, harmonic i)=4986751637341 :=
  append_harmonic 315 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 347 32=464080784620 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 155 379, harmonic i)=5450832421961 :=
  append_harmonic 347 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 379 32=424610214792 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 155 411, harmonic i)=5875442636753 :=
  append_harmonic 379 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 411 32=390841213183 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 155 443, harmonic i)=6266283849936 :=
  append_harmonic 411 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 443 32=351520167287 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 155 475, harmonic i)=6617804017223 :=
  append_harmonic 443 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 475 32=314598469468 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 155 507, harmonic i)=6932402486691 :=
  append_harmonic 475 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 507 32=279983002640 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 155 539, harmonic i)=7212385489331 :=
  append_harmonic 507 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 539 32=252042405704 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 155 571, harmonic i)=7464427895035 :=
  append_harmonic 539 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 571 32=224660234589 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 155 603, harmonic i)=7689088129624 :=
  append_harmonic 571 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 603 32=183823780217 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 155 635, harmonic i)=7872911909841 :=
  append_harmonic 603 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 635 32=161403300177 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 155 667, harmonic i)=8034315210018 :=
  append_harmonic 635 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 667 32=153402112359 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 155 699, harmonic i)=8187717322377 :=
  append_harmonic 667 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 699 32=143248547395 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 155 731, harmonic i)=8330965869772 :=
  append_harmonic 699 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 731 8=32188970832 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 155 739, harmonic i)=8363154840604 :=
  append_harmonic 731 8 harmonicPrefix17 (by decide) part18

theorem harmonic_exact : (∑ i∈Ico 155 739,harmonic i)=8363154840604 :=
  harmonicPrefix18

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1550)) 76153220382+584

theorem positive_height {h : ℕ} (first : 1550≤ h) (last : h<1558) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3040/scale:ℕ):ℤ) -
      ((8363154840604+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 621 scale+149792311111 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1550
