import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1982
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff801
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1982. -/

namespace OppermannP2.D9Terminal.H1982

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1982

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff801.output

private def lowerLane : ℕ := packedLowerTail% physical, 3204
private def topLane : ℕ := packedUpperTail% physical, 7037

def rough (h : ℕ) : ℕ := roughRead lowerLane 3204 h
def top (h : ℕ) : ℕ := topRead topLane 7037 h 3916 958

theorem rough_checked {h : ℕ} (last : h<2009) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2009) :
    (∑ i∈Ico 958 979,markedBitWords (expandQuarter physical) (offset h) 801 3916 i) ≤ top h :=
  top_le (start:=7037) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal801Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint801
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-801 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal801Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 801=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint801

open Lean Elab Term in
elab "terminal801Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper801 : ℕ := terminal801Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 801 3916 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-200]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-200]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper801⟩ 801 3916 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper801 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper801⟩ 801 3916 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 200 start,harmonic i)=a) (room : 200≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 200 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 200 32=1020266839328 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 200 232, harmonic i)=1020266839328 :=
  (harmonicGroup_eq 200 32).trans part0

private theorem part1 : harmonicGroup 232 32=860229682101 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 200 264, harmonic i)=1880496521429 :=
  append_harmonic 232 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 264 32=730297004503 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 200 296, harmonic i)=2610793525932 :=
  append_harmonic 264 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 296 32=627477363463 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 200 328, harmonic i)=3238270889395 :=
  append_harmonic 296 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 328 32=546715501359 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 200 360, harmonic i)=3784986390754 :=
  append_harmonic 328 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 360 32=482150930703 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 200 392, harmonic i)=4267137321457 :=
  append_harmonic 360 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 392 32=430140308524 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 200 424, harmonic i)=4697277629981 :=
  append_harmonic 392 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 424 32=388837884895 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 200 456, harmonic i)=5086115514876 :=
  append_harmonic 424 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 456 32=357195000811 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 200 488, harmonic i)=5443310515687 :=
  append_harmonic 456 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 488 32=333883489776 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 200 520, harmonic i)=5777194005463 :=
  append_harmonic 488 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 520 32=314077202629 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 200 552, harmonic i)=6091271208092 :=
  append_harmonic 520 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 552 32=290815683624 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 200 584, harmonic i)=6382086891716 :=
  append_harmonic 552 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 584 32=267181537586 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 200 616, harmonic i)=6649268429302 :=
  append_harmonic 584 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 616 32=245071035580 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 200 648, harmonic i)=6894339464882 :=
  append_harmonic 616 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 648 32=224119757545 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 200 680, harmonic i)=7118459222427 :=
  append_harmonic 648 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 680 32=204713158169 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 200 712, harmonic i)=7323172380596 :=
  append_harmonic 680 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 712 32=193083155003 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 200 744, harmonic i)=7516255535599 :=
  append_harmonic 712 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 744 32=171930135894 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 200 776, harmonic i)=7688185671493 :=
  append_harmonic 744 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 776 32=147735741164 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 200 808, harmonic i)=7835921412657 :=
  append_harmonic 776 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 808 32=130734599483 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 200 840, harmonic i)=7966656012140 :=
  append_harmonic 808 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 840 32=126347688589 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 200 872, harmonic i)=8093003700729 :=
  append_harmonic 840 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 872 32=122888070844 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 200 904, harmonic i)=8215891771573 :=
  append_harmonic 872 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 904 32=119783813176 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 200 936, harmonic i)=8335675584749 :=
  append_harmonic 904 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 936 22=79939969427 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 200 958, harmonic i)=8415615554176 :=
  append_harmonic 936 22 harmonicPrefix22 (by decide) part23

theorem harmonic_exact : (∑ i∈Ico 200 958,harmonic i)=8415615554176 :=
  harmonicPrefix23

def spatialLimit (h : ℕ) : ℕ := if h<1994 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 1982≤ h) (last : h<2009) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3916/scale:ℕ):ℤ) -
      ((8415615554176+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 801 scale+129042341866 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1982
