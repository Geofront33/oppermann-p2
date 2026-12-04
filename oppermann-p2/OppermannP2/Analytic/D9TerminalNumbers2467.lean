import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2467
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff997
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2467. -/

namespace OppermannP2.D9Terminal.H2467

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2467

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff997.output

private def lowerLane : ℕ := packedLowerTail% physical, 2208
private def topLane : ℕ := packedUpperTail% physical, 7013

def rough (h : ℕ) : ℕ := roughRead lowerLane 2208 h
def top (h : ℕ) : ℕ := topRead topLane 7013 h 4886 1201

theorem rough_checked {h : ℕ} (last : h<2507) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2507) :
    (∑ i∈Ico 1201 1222,markedBitWords (expandQuarter physical) (offset h) 997 4886 i) ≤ top h :=
  top_le (start:=7013) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal997Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint997
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-997 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal997Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 997=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint997

open Lean Elab Term in
elab "terminal997Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper997 : ℕ := terminal997Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 997 4886 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-249]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-249]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper997⟩ 997 4886 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper997 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper997⟩ 997 4886 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 249 start,harmonic i)=a) (room : 249≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 249 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 249 32=834422523265 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 249 281, harmonic i)=834422523265 :=
  (harmonicGroup_eq 249 32).trans part0

private theorem part1 : harmonicGroup 281 32=726760952448 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 249 313, harmonic i)=1561183475713 :=
  append_harmonic 281 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 313 32=634476830408 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 249 345, harmonic i)=2195660306121 :=
  append_harmonic 313 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 345 32=558645048704 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 249 377, harmonic i)=2754305354825 :=
  append_harmonic 345 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 377 32=495432639437 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 249 409, harmonic i)=3249737994262 :=
  append_harmonic 377 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 409 32=443518285331 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 249 441, harmonic i)=3693256279593 :=
  append_harmonic 409 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 441 32=400136260830 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 249 473, harmonic i)=4093392540423 :=
  append_harmonic 441 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 473 32=363578878287 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 249 505, harmonic i)=4456971418710 :=
  append_harmonic 473 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 505 32=332905325627 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 249 537, harmonic i)=4789876744337 :=
  append_harmonic 505 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 537 32=307470486901 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 249 569, harmonic i)=5097347231238 :=
  append_harmonic 537 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 569 32=286941672917 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 249 601, harmonic i)=5384288904155 :=
  append_harmonic 569 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 601 32=271041725913 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 249 633, harmonic i)=5655330630068 :=
  append_harmonic 601 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 633 32=257901273469 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 249 665, harmonic i)=5913231903537 :=
  append_harmonic 633 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 665 32=245110831505 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 249 697, harmonic i)=6158342735042 :=
  append_harmonic 665 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 697 32=229485033965 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 249 729, harmonic i)=6387827769007 :=
  append_harmonic 697 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 729 32=214404894173 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 249 761, harmonic i)=6602232663180 :=
  append_harmonic 729 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 761 32=200109086568 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 249 793, harmonic i)=6802341749748 :=
  append_harmonic 761 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 793 32=186466443064 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 249 825, harmonic i)=6988808192812 :=
  append_harmonic 793 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 825 32=173347647214 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 249 857, harmonic i)=7162155840026 :=
  append_harmonic 825 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 857 32=161421019533 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 249 889, harmonic i)=7323576859559 :=
  append_harmonic 857 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 889 32=154843271723 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 249 921, harmonic i)=7478420131282 :=
  append_harmonic 889 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 921 32=142431596683 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 249 953, harmonic i)=7620851727965 :=
  append_harmonic 921 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 953 32=126883455428 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 249 985, harmonic i)=7747735183393 :=
  append_harmonic 953 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 985 32=111556966829 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 249 1017, harmonic i)=7859292150222 :=
  append_harmonic 985 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1017 32=103349449699 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 249 1049, harmonic i)=7962641599921 :=
  append_harmonic 1017 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1049 32=100772009635 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 249 1081, harmonic i)=8063413609556 :=
  append_harmonic 1049 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1081 32=98492024694 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 249 1113, harmonic i)=8161905634250 :=
  append_harmonic 1081 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1113 32=96554333963 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 249 1145, harmonic i)=8258459968213 :=
  append_harmonic 1113 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1145 32=94866533246 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 249 1177, harmonic i)=8353326501459 :=
  append_harmonic 1145 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1177 24=69650568622 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 249 1201, harmonic i)=8422977070081 :=
  append_harmonic 1177 24 harmonicPrefix28 (by decide) part29

theorem harmonic_exact : (∑ i∈Ico 249 1201,harmonic i)=8422977070081 :=
  harmonicPrefix29

def spatialLimit (h : ℕ) : ℕ := if h<2479 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2467≤ h) (last : h<2507) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4886/scale:ℕ):ℤ) -
      ((8422977070081+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 997 scale+128567238159 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2467
