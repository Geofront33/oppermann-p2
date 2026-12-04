import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1487
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff595
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1487. -/

namespace OppermannP2.D9Terminal.H1487

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1487

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff595.output

private def lowerLane : ℕ := packedLowerTail% physical, 4234
private def topLane : ℕ := packedUpperTail% physical, 7067

def rough (h : ℕ) : ℕ := roughRead lowerLane 4234 h
def top (h : ℕ) : ℕ := topRead topLane 7067 h 2916 708

theorem rough_checked {h : ℕ} (last : h<1494) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1494) :
    (∑ i∈Ico 708 729,markedBitWords (expandQuarter physical) (offset h) 595 2916 i) ≤ top h :=
  top_le (start:=7067) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal595Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint595
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-595 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal595Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 595=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint595

open Lean Elab Term in
elab "terminal595Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper595 : ℕ := terminal595Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 595 2916 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-148]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-148]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper595⟩ 595 2916 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper595 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper595⟩ 595 2916 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 148 start,harmonic i)=a) (room : 148≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 148 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 148 32=1314428872164 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 148 180, harmonic i)=1314428872164 :=
  (harmonicGroup_eq 148 32).trans part0

private theorem part1 : harmonicGroup 180 32=1067929219743 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 148 212, harmonic i)=2382358091907 :=
  append_harmonic 180 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 212 32=865985247951 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 148 244, harmonic i)=3248343339858 :=
  append_harmonic 212 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 244 32=719003954275 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 148 276, harmonic i)=3967347294133 :=
  append_harmonic 244 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 276 32=609926903746 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 148 308, harmonic i)=4577274197879 :=
  append_harmonic 276 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 308 32=528925503955 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 148 340, harmonic i)=5106199701834 :=
  append_harmonic 308 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 340 32=471442332230 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 148 372, harmonic i)=5577642034064 :=
  append_harmonic 340 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 372 32=431972451269 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 148 404, harmonic i)=6009614485333 :=
  append_harmonic 372 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 404 32=393627434263 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 148 436, harmonic i)=6403241919596 :=
  append_harmonic 404 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 436 32=351284724375 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 148 468, harmonic i)=6754526643971 :=
  append_harmonic 436 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 468 32=312301243902 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 148 500, harmonic i)=7066827887873 :=
  append_harmonic 468 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 500 32=276541716512 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 148 532, harmonic i)=7343369604385 :=
  append_harmonic 500 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 532 32=252282736380 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 148 564, harmonic i)=7595652340765 :=
  append_harmonic 532 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 564 32=212508526493 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 148 596, harmonic i)=7808160867258 :=
  append_harmonic 564 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 596 32=175318456187 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 148 628, harmonic i)=7983479323445 :=
  append_harmonic 596 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 628 32=163415182977 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 148 660, harmonic i)=8146894506422 :=
  append_harmonic 628 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 660 32=154161439953 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 148 692, harmonic i)=8301055946375 :=
  append_harmonic 660 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 692 16=72091452951 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 148 708, harmonic i)=8373147399326 :=
  append_harmonic 692 16 harmonicPrefix16 (by decide) part17

theorem harmonic_exact : (∑ i∈Ico 148 708,harmonic i)=8373147399326 :=
  harmonicPrefix17

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1487)) 75454214823+560

theorem positive_height {h : ℕ} (first : 1487≤ h) (last : h<1494) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2916/scale:ℕ):ℤ) -
      ((8373147399326+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 595 scale+152041984500 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1487
