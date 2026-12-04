import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1907
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff770
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1907. -/

namespace OppermannP2.D9Terminal.H1907

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1907

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff770.output

private def lowerLane : ℕ := packedLowerTail% physical, 3360
private def topLane : ℕ := packedUpperTail% physical, 7045

def rough (h : ℕ) : ℕ := roughRead lowerLane 3360 h
def top (h : ℕ) : ℕ := topRead topLane 7045 h 3766 921

theorem rough_checked {h : ℕ} (last : h<1931) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1931) :
    (∑ i∈Ico 921 942,markedBitWords (expandQuarter physical) (offset h) 770 3766 i) ≤ top h :=
  top_le (start:=7045) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal770Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint770
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-770 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal770Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 770=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint770

open Lean Elab Term in
elab "terminal770Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper770 : ℕ := terminal770Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 770 3766 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-192]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-192]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper770⟩ 770 3766 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper770 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper770⟩ 770 3766 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 192 start,harmonic i)=a) (room : 192≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 192 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 192 32=1050089821239 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 192 224, harmonic i)=1050089821239 :=
  (harmonicGroup_eq 192 32).trans part0

private theorem part1 : harmonicGroup 224 32=887244612873 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 192 256, harmonic i)=1937334434112 :=
  append_harmonic 224 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 256 32=748989891606 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 192 288, harmonic i)=2686324325718 :=
  append_harmonic 256 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 288 32=640547573124 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 192 320, harmonic i)=3326871898842 :=
  append_harmonic 288 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 320 32=556251814053 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 192 352, harmonic i)=3883123712895 :=
  append_harmonic 320 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 352 32=489196640444 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 192 384, harmonic i)=4372320353339 :=
  append_harmonic 352 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 384 32=435741409488 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 192 416, harmonic i)=4808061762827 :=
  append_harmonic 384 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 416 32=393935381653 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 192 448, harmonic i)=5201997144480 :=
  append_harmonic 416 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 448 32=362821862143 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 192 480, harmonic i)=5564819006623 :=
  append_harmonic 448 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 480 32=339548263777 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 192 512, harmonic i)=5904367270400 :=
  append_harmonic 480 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 512 32=317505106919 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 192 544, harmonic i)=6221872377319 :=
  append_harmonic 512 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 544 32=291254199629 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 192 576, harmonic i)=6513126576948 :=
  append_harmonic 544 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 576 32=266549154726 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 192 608, harmonic i)=6779675731674 :=
  append_harmonic 576 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 608 32=243332934600 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 192 640, harmonic i)=7023008666274 :=
  append_harmonic 608 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 640 32=221237989948 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 192 672, harmonic i)=7244246656222 :=
  append_harmonic 640 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 672 32=205373083522 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 192 704, harmonic i)=7449619739744 :=
  append_harmonic 672 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 704 32=187867654540 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 192 736, harmonic i)=7637487394284 :=
  append_harmonic 704 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 736 32=161551357604 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 192 768, harmonic i)=7799038751888 :=
  append_harmonic 736 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 768 32=139005346934 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 192 800, harmonic i)=7938044098822 :=
  append_harmonic 768 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 800 32=132365604110 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 192 832, harmonic i)=8070409702932 :=
  append_harmonic 800 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 832 32=128464590681 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 192 864, harmonic i)=8198874293613 :=
  append_harmonic 832 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 864 32=125048910332 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 192 896, harmonic i)=8323923203945 :=
  append_harmonic 864 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 896 25=94487795321 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 192 921, harmonic i)=8418410999266 :=
  append_harmonic 896 25 harmonicPrefix21 (by decide) part22

theorem harmonic_exact : (∑ i∈Ico 192 921,harmonic i)=8418410999266 :=
  harmonicPrefix22

def spatialLimit (h : ℕ) : ℕ := if h<1919 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 1907≤ h) (last : h<1931) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3766/scale:ℕ):ℤ) -
      ((8418410999266+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 770 scale+130464618308 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1907
