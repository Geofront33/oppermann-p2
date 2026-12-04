import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2391
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff966
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2391. -/

namespace OppermannP2.D9Terminal.H2391

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2391

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff966.output

private def lowerLane : ℕ := packedLowerTail% physical, 2364
private def topLane : ℕ := packedUpperTail% physical, 7017

def rough (h : ℕ) : ℕ := roughRead lowerLane 2364 h
def top (h : ℕ) : ℕ := topRead topLane 7017 h 4734 1163

theorem rough_checked {h : ℕ} (last : h<2429) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2429) :
    (∑ i∈Ico 1163 1184,markedBitWords (expandQuarter physical) (offset h) 966 4734 i) ≤ top h :=
  top_le (start:=7017) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal966Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint966
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-966 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal966Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 966=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint966

open Lean Elab Term in
elab "terminal966Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper966 : ℕ := terminal966Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 966 4734 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-241]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-241]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper966⟩ 966 4734 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper966 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper966⟩ 966 4734 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 241 start,harmonic i)=a) (room : 241≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 241 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 241 32=852961939793 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 241 273, harmonic i)=852961939793 :=
  (harmonicGroup_eq 241 32).trans part0

private theorem part1 : harmonicGroup 273 32=745989928074 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 241 305, harmonic i)=1598951867867 :=
  append_harmonic 273 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 305 32=648754424579 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 241 337, harmonic i)=2247706292446 :=
  append_harmonic 305 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 337 32=569279036354 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 241 369, harmonic i)=2816985328800 :=
  append_harmonic 337 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 369 32=503448730488 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 241 401, harmonic i)=3320434059288 :=
  append_harmonic 369 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 401 32=449739534767 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 241 433, harmonic i)=3770173594055 :=
  append_harmonic 401 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 433 32=404973306989 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 241 465, harmonic i)=4175146901044 :=
  append_harmonic 433 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 465 32=367469464297 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 241 497, harmonic i)=4542616365341 :=
  append_harmonic 465 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 497 32=336239453249 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 241 529, harmonic i)=4878855818590 :=
  append_harmonic 497 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 529 32=310658316178 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 241 561, harmonic i)=5189514134768 :=
  append_harmonic 529 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 561 32=290385568153 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 241 593, harmonic i)=5479899702921 :=
  append_harmonic 561 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 593 32=274794985626 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 241 625, harmonic i)=5754694688547 :=
  append_harmonic 593 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 625 32=261367659362 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 241 657, harmonic i)=6016062347909 :=
  append_harmonic 625 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 657 32=246389699686 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 241 689, harmonic i)=6262452047595 :=
  append_harmonic 657 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 689 32=229762580160 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 241 721, harmonic i)=6492214627755 :=
  append_harmonic 689 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 721 32=214075158396 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 241 753, harmonic i)=6706289786151 :=
  append_harmonic 721 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 753 32=199247804621 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 241 785, harmonic i)=6905537590772 :=
  append_harmonic 753 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 785 32=185022852785 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 241 817, harmonic i)=7090560443557 :=
  append_harmonic 785 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 817 32=171300943953 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 241 849, harmonic i)=7261861387510 :=
  append_harmonic 817 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 849 32=162193311946 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 241 881, harmonic i)=7424054699456 :=
  append_harmonic 849 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 881 32=152660163212 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 241 913, harmonic i)=7576714862668 :=
  append_harmonic 881 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 913 32=136150429628 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 241 945, harmonic i)=7712865292296 :=
  append_harmonic 913 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 945 32=119711667532 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 241 977, harmonic i)=7832576959828 :=
  append_harmonic 945 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 977 32=107739859234 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 241 1009, harmonic i)=7940316819062 :=
  append_harmonic 977 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1009 32=104654410845 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 241 1041, harmonic i)=8044971229907 :=
  append_harmonic 1009 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1041 32=102162603387 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 241 1073, harmonic i)=8147133833294 :=
  append_harmonic 1041 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1073 32=100006255075 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 241 1105, harmonic i)=8247140088369 :=
  append_harmonic 1073 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1105 32=98192635006 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 241 1137, harmonic i)=8345332723375 :=
  append_harmonic 1105 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1137 26=77971316146 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 241 1163, harmonic i)=8423304039521 :=
  append_harmonic 1137 26 harmonicPrefix27 (by decide) part28

theorem harmonic_exact : (∑ i∈Ico 241 1163,harmonic i)=8423304039521 :=
  harmonicPrefix28

def spatialLimit (h : ℕ) : ℕ := if h<2403 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2391≤ h) (last : h<2429) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4734/scale:ℕ):ℤ) -
      ((8423304039521+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 966 scale+129132414978 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2391
