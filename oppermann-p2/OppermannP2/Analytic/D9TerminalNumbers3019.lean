import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3019
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1220
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3019. -/

namespace OppermannP2.D9Terminal.H3019

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3019

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1220.output

private def lowerLane : ℕ := packedLowerTail% physical, 1076
private def topLane : ℕ := packedUpperTail% physical, 6985

def rough (h : ℕ) : ℕ := roughRead lowerLane 1076 h
def top (h : ℕ) : ℕ := topRead topLane 6985 h 5990 1477

theorem rough_checked {h : ℕ} (last : h<3073) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3073) :
    (∑ i∈Ico 1477 1498,markedBitWords (expandQuarter physical) (offset h) 1220 5990 i) ≤ top h :=
  top_le (start:=6985) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1220Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1220
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1220 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1220Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1220=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1220

open Lean Elab Term in
elab "terminal1220Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1220 : ℕ := terminal1220Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1220 5990 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-305]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-305]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1220⟩ 1220 5990 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1220 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1220⟩ 1220 5990 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 305 start,harmonic i)=a) (room : 305≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 305 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 305 32=696317618402 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 305 337, harmonic i)=696317618402 :=
  (harmonicGroup_eq 305 32).trans part0

private theorem part1 : harmonicGroup 337 32=616683503237 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 305 369, harmonic i)=1313001121639 :=
  append_harmonic 337 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 369 32=550333313484 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 305 401, harmonic i)=1863334435123 :=
  append_harmonic 369 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 401 32=494250813378 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 305 433, harmonic i)=2357585248501 :=
  append_harmonic 401 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 433 32=446216917560 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 305 465, harmonic i)=2803802166061 :=
  append_harmonic 433 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 465 32=404672672670 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 305 497, harmonic i)=3208474838731 :=
  append_harmonic 465 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 497 32=369333703393 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 305 529, harmonic i)=3577808542124 :=
  append_harmonic 497 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 529 32=338948827353 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 305 561, harmonic i)=3916757369477 :=
  append_harmonic 529 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 561 32=312485944967 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 305 593, harmonic i)=4229243314444 :=
  append_harmonic 561 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 593 32=289471199806 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 305 625, harmonic i)=4518714514250 :=
  append_harmonic 593 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 625 32=269539402592 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 305 657, harmonic i)=4788253916842 :=
  append_harmonic 625 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 657 32=252421750784 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 305 689, harmonic i)=5040675667626 :=
  append_harmonic 657 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 689 32=237942414425 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 305 721, harmonic i)=5278618082051 :=
  append_harmonic 689 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 721 32=226048487712 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 305 753, harmonic i)=5504666569763 :=
  append_harmonic 721 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 753 32=216488015889 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 305 785, harmonic i)=5721154585652 :=
  append_harmonic 753 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 785 32=207982885755 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 305 817, harmonic i)=5929137471407 :=
  append_harmonic 785 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 817 32=199616546081 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 305 849, harmonic i)=6128754017488 :=
  append_harmonic 817 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 849 32=189193492743 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 305 881, harmonic i)=6317947510231 :=
  append_harmonic 849 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 881 32=179005814636 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 305 913, harmonic i)=6496953324867 :=
  append_harmonic 881 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 913 32=169290524293 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 305 945, harmonic i)=6666243849160 :=
  append_harmonic 913 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 945 32=159948171627 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 305 977, harmonic i)=6826192020787 :=
  append_harmonic 945 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 977 32=150956396198 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 305 1009, harmonic i)=6977148416985 :=
  append_harmonic 977 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1009 32=142246501205 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 305 1041, harmonic i)=7119394918190 :=
  append_harmonic 1009 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1041 32=133753078732 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 305 1073, harmonic i)=7253147996922 :=
  append_harmonic 1041 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1073 32=127990244446 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 305 1105, harmonic i)=7381138241368 :=
  append_harmonic 1073 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1105 32=123723784508 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 305 1137, harmonic i)=7504862025876 :=
  append_harmonic 1105 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1137 32=114246573077 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 305 1169, harmonic i)=7619108598953 :=
  append_harmonic 1137 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1169 32=103946030866 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 305 1201, harmonic i)=7723054629819 :=
  append_harmonic 1169 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1201 32=93658373019 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 305 1233, harmonic i)=7816713002838 :=
  append_harmonic 1201 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1233 32=85285959017 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 305 1265, harmonic i)=7901998961855 :=
  append_harmonic 1233 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1265 32=82951656376 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 305 1297, harmonic i)=7984950618231 :=
  append_harmonic 1265 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1297 32=81282251485 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 305 1329, harmonic i)=8066232869716 :=
  append_harmonic 1297 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1329 32=79786075506 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 305 1361, harmonic i)=8146018945222 :=
  append_harmonic 1329 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1361 32=78503819350 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 305 1393, harmonic i)=8224522764572 :=
  append_harmonic 1361 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1393 32=77442356808 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 305 1425, harmonic i)=8301965121380 :=
  append_harmonic 1393 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1425 32=76612040478 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 305 1457, harmonic i)=8378577161858 :=
  append_harmonic 1425 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1457 20=47111832856 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 305 1477, harmonic i)=8425688994714 :=
  append_harmonic 1457 20 harmonicPrefix35 (by decide) part36

theorem harmonic_exact : (∑ i∈Ico 305 1477,harmonic i)=8425688994714 :=
  harmonicPrefix36

def spatialLimit (h : ℕ) : ℕ := if h<3031 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3019≤ h) (last : h<3073) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5990/scale:ℕ):ℤ) -
      ((8425688994714+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1220 scale+125455523420 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3019
