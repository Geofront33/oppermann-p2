import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9QuarterReadouts
import OppermannP2.Analytic.D9CoarseLevels597ThreeQuarterMixed
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff256
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 597. -/

namespace OppermannP2.D9Terminal.H597ThreeQuarterMixed

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels597ThreeQuarterMixed

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff256.output

private def lowerLane : ℕ := packedLowerTail% physical, 6022
private def topLane : ℕ := packedUpperTail% physical, 7107

def rough (a : ℕ) : ℕ := QuarterReadouts.roughRead lowerLane 6022 a
def top (a : ℕ) : ℕ := QuarterReadouts.topRead topLane 7107 a 1168 271

theorem rough_checked {a : ℕ} (last : a<2397) :
    scale-expandQuarter physical false (scoreOffset a)=rough a :=
  QuarterReadouts.rough_eq (by rfl) (by unfold scoreOffset; omega)

theorem top_checked {a : ℕ} (last : a<2397) :
    (∑ i∈Ico 271 292,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1168 i) ≤ top a :=
  QuarterReadouts.top_le (start:=7107) (by rfl) (by unfold scoreOffset; omega) (by decide)

open Lean Elab Term in
elab "terminal256Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint256
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-256 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal256Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 256=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint256

open Lean Elab Term in
elab "terminal256Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper256 : ℕ := terminal256Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 256 1168 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-64]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-64]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper256⟩ 256 1168 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper256 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper256⟩ 256 1168 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 64 start,harmonic i)=a) (room : 64≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 64 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 64 32=2675632095006 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 64 96, harmonic i)=2675632095006 :=
  (harmonicGroup_eq 64 32).trans part0

private theorem part1 : harmonicGroup 96 32=1696619562179 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 64 128, harmonic i)=4372251657185 :=
  append_harmonic 96 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 128 32=1273731436084 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 64 160, harmonic i)=5645983093269 :=
  append_harmonic 128 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 160 32=996792125356 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 64 192, harmonic i)=6642775218625 :=
  append_harmonic 160 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 192 32=737784331474 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 64 224, harmonic i)=7380559550099 :=
  append_harmonic 192 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 224 32=521264333901 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 64 256, harmonic i)=7901823884000 :=
  append_harmonic 224 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 256 15=219962181849 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 64 271, harmonic i)=8121786065849 :=
  append_harmonic 256 15 harmonicPrefix5 (by decide) part6

theorem harmonic_exact : (∑ i∈Ico 64 271,harmonic i)=8121786065849 :=
  harmonicPrefix6



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H597ThreeQuarterMixed
