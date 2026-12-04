import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2318
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff936
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2318. -/

namespace OppermannP2.D9Terminal.H2318

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2318

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff936.output

private def lowerLane : ℕ := packedLowerTail% physical, 2514
private def topLane : ℕ := packedUpperTail% physical, 7019

def rough (h : ℕ) : ℕ := roughRead lowerLane 2514 h
def top (h : ℕ) : ℕ := topRead topLane 7019 h 4588 1126

theorem rough_checked {h : ℕ} (last : h<2354) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2354) :
    (∑ i∈Ico 1126 1147,markedBitWords (expandQuarter physical) (offset h) 936 4588 i) ≤ top h :=
  top_le (start:=7019) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal936Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint936
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-936 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal936Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 936=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint936

open Lean Elab Term in
elab "terminal936Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper936 : ℕ := terminal936Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 936 4588 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-234]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-234]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper936⟩ 936 4588 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper936 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper936⟩ 936 4588 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 234 start,harmonic i)=a) (room : 234≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 234 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 234 32=891128555867 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 234 266, harmonic i)=891128555867 :=
  (harmonicGroup_eq 234 32).trans part0

private theorem part1 : harmonicGroup 266 32=762955551098 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 234 298, harmonic i)=1654084106965 :=
  append_harmonic 266 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 298 32=661082351142 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 234 330, harmonic i)=2315166458107 :=
  append_harmonic 298 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 330 32=578214897185 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 234 362, harmonic i)=2893381355292 :=
  append_harmonic 330 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 362 32=510061115573 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 234 394, harmonic i)=3403442470865 :=
  append_harmonic 362 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 394 32=454744657799 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 234 426, harmonic i)=3858187128664 :=
  append_harmonic 394 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 426 32=408753921624 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 234 458, harmonic i)=4266941050288 :=
  append_harmonic 426 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 458 32=370481176197 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 234 490, harmonic i)=4637422226485 :=
  append_harmonic 458 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 490 32=338924741603 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 234 522, harmonic i)=4976346968088 :=
  append_harmonic 490 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 522 32=313410124042 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 234 554, harmonic i)=5289757092130 :=
  append_harmonic 522 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 554 32=293666193106 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 234 586, harmonic i)=5583423285236 :=
  append_harmonic 554 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 586 32=278151413823 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 234 618, harmonic i)=5861574699059 :=
  append_harmonic 586 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 618 32=263935717232 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 234 650, harmonic i)=6125510416291 :=
  append_harmonic 618 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 650 32=246566967208 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 234 682, harmonic i)=6372077383499 :=
  append_harmonic 650 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 682 32=229346863112 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 234 714, harmonic i)=6601424246611 :=
  append_harmonic 682 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 714 32=213135977047 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 234 746, harmonic i)=6814560223658 :=
  append_harmonic 714 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 746 32=197652251190 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 234 778, harmonic i)=7012212474848 :=
  append_harmonic 746 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 778 32=182811693943 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 234 810, harmonic i)=7195024168791 :=
  append_harmonic 778 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 810 32=170168241152 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 234 842, harmonic i)=7365192409943 :=
  append_harmonic 810 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 842 32=162418885042 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 234 874, harmonic i)=7527611294985 :=
  append_harmonic 842 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 874 32=146223622016 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 234 906, harmonic i)=7673834917001 :=
  append_harmonic 874 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 906 32=128586167066 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 234 938, harmonic i)=7802421084067 :=
  append_harmonic 906 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 938 32=113279194092 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 234 970, harmonic i)=7915700278159 :=
  append_harmonic 938 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 970 32=108701490171 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 234 1002, harmonic i)=8024401768330 :=
  append_harmonic 970 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1002 32=105983157039 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 234 1034, harmonic i)=8130384925369 :=
  append_harmonic 1002 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1034 32=103586310981 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 234 1066, harmonic i)=8233971236350 :=
  append_harmonic 1034 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1066 32=101587241180 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 234 1098, harmonic i)=8335558477530 :=
  append_harmonic 1066 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1098 28=86738086772 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 234 1126, harmonic i)=8422296564302 :=
  append_harmonic 1098 28 harmonicPrefix26 (by decide) part27

theorem harmonic_exact : (∑ i∈Ico 234 1126,harmonic i)=8422296564302 :=
  harmonicPrefix27

def spatialLimit (h : ℕ) : ℕ := if h<2330 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2318≤ h) (last : h<2354) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4588/scale:ℕ):ℤ) -
      ((8422296564302+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 936 scale+130117259624 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2318
