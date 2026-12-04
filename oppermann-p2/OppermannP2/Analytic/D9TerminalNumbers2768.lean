import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2768
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1118
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2768. -/

namespace OppermannP2.D9Terminal.H2768

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2768

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1118.output

private def lowerLane : ℕ := packedLowerTail% physical, 1590
private def topLane : ℕ := packedUpperTail% physical, 6995

def rough (h : ℕ) : ℕ := roughRead lowerLane 1590 h
def top (h : ℕ) : ℕ := topRead topLane 6995 h 5488 1351

theorem rough_checked {h : ℕ} (last : h<2816) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2816) :
    (∑ i∈Ico 1351 1372,markedBitWords (expandQuarter physical) (offset h) 1118 5488 i) ≤ top h :=
  top_le (start:=6995) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1118Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1118
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1118 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1118Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1118=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1118

open Lean Elab Term in
elab "terminal1118Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1118 : ℕ := terminal1118Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1118 5488 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-279]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-279]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1118⟩ 1118 5488 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1118 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1118⟩ 1118 5488 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 279 start,harmonic i)=a) (room : 279≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 279 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 279 32=744629660165 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 279 311, harmonic i)=744629660165 :=
  (harmonicGroup_eq 279 32).trans part0

private theorem part1 : harmonicGroup 311 32=663711465702 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 279 343, harmonic i)=1408341125867 :=
  append_harmonic 311 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 343 32=586915845061 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 279 375, harmonic i)=1995256970928 :=
  append_harmonic 343 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 375 32=522751941926 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 279 407, harmonic i)=2518008912854 :=
  append_harmonic 375 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 407 32=468372042954 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 279 439, harmonic i)=2986380955808 :=
  append_harmonic 407 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 439 32=422186418472 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 279 471, harmonic i)=3408567374280 :=
  append_harmonic 439 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 471 32=383496168460 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 279 503, harmonic i)=3792063542740 :=
  append_harmonic 471 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 503 32=350310950827 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 279 535, harmonic i)=4142374493567 :=
  append_harmonic 503 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 535 32=321806476838 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 279 567, harmonic i)=4464180970405 :=
  append_harmonic 535 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 567 32=297385272076 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 279 599, harmonic i)=4761566242481 :=
  append_harmonic 567 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 599 32=276699666260 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 279 631, harmonic i)=5038265908741 :=
  append_harmonic 599 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 631 32=259475664525 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 279 663, harmonic i)=5297741573266 :=
  append_harmonic 631 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 663 32=245603543204 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 279 695, harmonic i)=5543345116470 :=
  append_harmonic 663 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 695 32=234492684844 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 279 727, harmonic i)=5777837801314 :=
  append_harmonic 695 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 727 32=224596651376 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 279 759, harmonic i)=6002434452690 :=
  append_harmonic 727 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 759 32=213749039365 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 279 791, harmonic i)=6216183492055 :=
  append_harmonic 759 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 791 32=201233859631 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 279 823, harmonic i)=6417417351686 :=
  append_harmonic 791 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 823 32=189401721866 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 279 855, harmonic i)=6606819073552 :=
  append_harmonic 823 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 855 32=178112167290 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 279 887, harmonic i)=6784931240842 :=
  append_harmonic 855 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 887 32=167295271295 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 279 919, harmonic i)=6952226512137 :=
  append_harmonic 887 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 919 32=156838004243 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 279 951, harmonic i)=7109064516380 :=
  append_harmonic 919 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 951 32=146681163249 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 279 983, harmonic i)=7255745679629 :=
  append_harmonic 951 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 983 32=139730875744 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 279 1015, harmonic i)=7395476555373 :=
  append_harmonic 983 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1015 32=134038050923 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 279 1047, harmonic i)=7529514606296 :=
  append_harmonic 1015 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1047 32=122269086739 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 279 1079, harmonic i)=7651783693035 :=
  append_harmonic 1047 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1079 32=110023609455 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 279 1111, harmonic i)=7761807302490 :=
  append_harmonic 1079 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1111 32=97951219225 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 279 1143, harmonic i)=7859758521715 :=
  append_harmonic 1111 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1143 32=91708611016 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 279 1175, harmonic i)=7951467132731 :=
  append_harmonic 1143 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1175 32=89640097162 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 279 1207, harmonic i)=8041107229893 :=
  append_harmonic 1175 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1207 32=87790740564 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 279 1239, harmonic i)=8128897970457 :=
  append_harmonic 1207 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1239 32=86178204970 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 279 1271, harmonic i)=8215076175427 :=
  append_harmonic 1239 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1271 32=84860827104 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 279 1303, harmonic i)=8299937002531 :=
  append_harmonic 1271 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1303 32=83704067992 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 279 1335, harmonic i)=8383641070523 :=
  append_harmonic 1303 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1335 16=41051785229 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 279 1351, harmonic i)=8424692855752 :=
  append_harmonic 1335 16 harmonicPrefix32 (by decide) part33

theorem harmonic_exact : (∑ i∈Ico 279 1351,harmonic i)=8424692855752 :=
  harmonicPrefix33

def spatialLimit (h : ℕ) : ℕ := if h<2780 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2768≤ h) (last : h<2816) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5488/scale:ℕ):ℤ) -
      ((8424692855752+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1118 scale+127860514173 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2768
