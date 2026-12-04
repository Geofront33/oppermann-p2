import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels1096
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff443
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1096. -/

namespace OppermannP2.D9Terminal.H1096

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1096

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff443.output

private def lowerLane : ℕ := packedLowerTail% physical, 5010
private def topLane : ℕ := packedUpperTail% physical, 7087

def rough (h : ℕ) : ℕ := roughRead lowerLane 5010 h
def top (h : ℕ) : ℕ := topRead topLane 7087 h 2160 519

theorem rough_checked {h : ℕ} (last : h<1106) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1106) :
    (∑ i∈Ico 519 540,markedBitWords (expandQuarter physical) (offset h) 443 2160 i) ≤ top h :=
  top_le (start:=7087) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal443Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint443
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-443 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal443Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 443=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint443

open Lean Elab Term in
elab "terminal443Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper443 : ℕ := terminal443Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 443 2160 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-110]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-110]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper443⟩ 443 2160 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper443 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper443⟩ 443 2160 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 110 start,harmonic i)=a) (room : 110≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 110 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 110 32=1696332044370 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 110 142, harmonic i)=1696332044370 :=
  (harmonicGroup_eq 110 32).trans part0

private theorem part1 : harmonicGroup 142 32=1286536937172 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 110 174, harmonic i)=2982868981542 :=
  append_harmonic 142 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 174 32=991941159852 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 110 206, harmonic i)=3974810141394 :=
  append_harmonic 174 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 206 32=796366856596 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 110 238, harmonic i)=4771176997990 :=
  append_harmonic 206 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 238 32=667451521738 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 110 270, harmonic i)=5438628519728 :=
  append_harmonic 238 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 270 32=588308313020 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 110 302, harmonic i)=6026936832748 :=
  append_harmonic 270 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 302 32=513938314785 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 110 334, harmonic i)=6540875147533 :=
  append_harmonic 302 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 334 32=439576272507 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 110 366, harmonic i)=6980451420040 :=
  append_harmonic 334 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 366 32=372108626695 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 110 398, harmonic i)=7352560046735 :=
  append_harmonic 366 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 398 32=307797811266 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 110 430, harmonic i)=7660357858001 :=
  append_harmonic 398 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 430 32=247835517623 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 110 462, harmonic i)=7908193375624 :=
  append_harmonic 430 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 462 32=228528089513 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 110 494, harmonic i)=8136721465137 :=
  append_harmonic 462 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 494 25=170811770840 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 110 519, harmonic i)=8307533235977 :=
  append_harmonic 494 25 harmonicPrefix11 (by decide) part12

theorem harmonic_exact : (∑ i∈Ico 110 519,harmonic i)=8307533235977 :=
  harmonicPrefix12

def spatialLimit (h : ℕ) : ℕ := 88825267632

theorem positive_height {h : ℕ} (first : 1096≤ h) (last : h<1106) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2160/scale:ℕ):ℤ) -
      ((8307533235977+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 443 scale+129511899024 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1096
