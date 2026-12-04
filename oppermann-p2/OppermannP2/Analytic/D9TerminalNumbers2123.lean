import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2123
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff858
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2123. -/

namespace OppermannP2.D9Terminal.H2123

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2123

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff858.output

private def lowerLane : ℕ := packedLowerTail% physical, 2916
private def topLane : ℕ := packedUpperTail% physical, 7033

def rough (h : ℕ) : ℕ := roughRead lowerLane 2916 h
def top (h : ℕ) : ℕ := topRead topLane 7033 h 4198 1029

theorem rough_checked {h : ℕ} (last : h<2153) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2153) :
    (∑ i∈Ico 1029 1050,markedBitWords (expandQuarter physical) (offset h) 858 4198 i) ≤ top h :=
  top_le (start:=7033) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal858Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint858
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-858 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal858Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 858=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint858

open Lean Elab Term in
elab "terminal858Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper858 : ℕ := terminal858Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 858 4198 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-214]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-214]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper858⟩ 858 4198 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper858 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper858⟩ 858 4198 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 214 start,harmonic i)=a) (room : 214≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 214 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 214 32=951282277377 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 214 246, harmonic i)=951282277377 :=
  (harmonicGroup_eq 214 32).trans part0

private theorem part1 : harmonicGroup 246 32=817763464960 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 214 278, harmonic i)=1769045742337 :=
  append_harmonic 246 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 278 32=700615566644 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 214 310, harmonic i)=2469661308981 :=
  append_harmonic 278 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 310 32=606677184105 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 214 342, harmonic i)=3076338493086 :=
  append_harmonic 310 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 342 32=531413279248 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 214 374, harmonic i)=3607751772334 :=
  append_harmonic 342 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 374 32=470881592434 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 214 406, harmonic i)=4078633364768 :=
  append_harmonic 374 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 406 32=421302599248 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 214 438, harmonic i)=4499935964016 :=
  append_harmonic 406 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 438 32=380967187834 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 214 470, harmonic i)=4880903151850 :=
  append_harmonic 438 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 470 32=348784173066 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 214 502, harmonic i)=5229687324916 :=
  append_harmonic 470 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 502 32=324274646523 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 214 534, harmonic i)=5553961971439 :=
  append_harmonic 502 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 534 32=305424016289 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 214 566, harmonic i)=5859385987728 :=
  append_harmonic 534 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 566 32=288221835355 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 214 598, harmonic i)=6147607823083 :=
  append_harmonic 566 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 598 32=267312298056 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 214 630, harmonic i)=6414920121139 :=
  append_harmonic 598 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 630 32=246994914314 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 214 662, harmonic i)=6661915035453 :=
  append_harmonic 630 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 662 32=227810215206 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 214 694, harmonic i)=6889725250659 :=
  append_harmonic 662 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 694 32=209632625150 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 214 726, harmonic i)=7099357875809 :=
  append_harmonic 694 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 726 32=192379008024 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 214 758, harmonic i)=7291736883833 :=
  append_harmonic 726 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 758 32=181983632455 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 214 790, harmonic i)=7473720516288 :=
  append_harmonic 758 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 790 32=165890441120 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 214 822, harmonic i)=7639610957408 :=
  append_harmonic 790 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 822 32=144781163062 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 214 854, harmonic i)=7784392120470 :=
  append_harmonic 822 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 854 32=125645360090 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 214 886, harmonic i)=7910037480560 :=
  append_harmonic 854 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 886 32=119250204305 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 214 918, harmonic i)=8029287684865 :=
  append_harmonic 886 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 918 32=116019521204 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 214 950, harmonic i)=8145307206069 :=
  append_harmonic 918 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 950 32=113190111845 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 214 982, harmonic i)=8258497317914 :=
  append_harmonic 950 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 982 32=110661640218 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 214 1014, harmonic i)=8369158958132 :=
  append_harmonic 982 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1014 15=50376977060 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 214 1029, harmonic i)=8419535935192 :=
  append_harmonic 1014 15 harmonicPrefix24 (by decide) part25

theorem harmonic_exact : (∑ i∈Ico 214 1029,harmonic i)=8419535935192 :=
  harmonicPrefix25

def spatialLimit (h : ℕ) : ℕ := if h<2135 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2123≤ h) (last : h<2153) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4198/scale:ℕ):ℤ) -
      ((8419535935192+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 858 scale+129025034168 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2123
