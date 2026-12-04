import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels911
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff368
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 911. -/

namespace OppermannP2.D9Terminal.H911

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels911

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff368.output

private def lowerLane : ℕ := packedLowerTail% physical, 5390
private def topLane : ℕ := packedUpperTail% physical, 7095

def rough (h : ℕ) : ℕ := roughRead lowerLane 5390 h
def top (h : ℕ) : ℕ := topRead topLane 7095 h 1785 426

theorem rough_checked {h : ℕ} (last : h<916) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<916) :
    (∑ i∈Ico 426 447,markedBitWords (expandQuarter physical) (offset h) 368 1785 i) ≤ top h :=
  top_le (start:=7095) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal368Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint368
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-368 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal368Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 368=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint368

open Lean Elab Term in
elab "terminal368Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper368 : ℕ := terminal368Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 368 1785 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-92]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-92]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper368⟩ 368 1785 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper368 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper368⟩ 368 1785 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 92 start,harmonic i)=a) (room : 92≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 92 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 92 32=2019260090971 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 92 124, harmonic i)=2019260090971 :=
  (harmonicGroup_eq 92 32).trans part0

private theorem part1 : harmonicGroup 124 32=1415863723906 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 92 156, harmonic i)=3435123814877 :=
  append_harmonic 124 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 156 32=1057766466623 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 92 188, harmonic i)=4492890281500 :=
  append_harmonic 156 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 188 32=838884137346 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 92 220, harmonic i)=5331774418846 :=
  append_harmonic 188 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 220 32=713948879999 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 92 252, harmonic i)=6045723298845 :=
  append_harmonic 220 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 252 32=604548928806 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 92 284, harmonic i)=6650272227651 :=
  append_harmonic 252 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 284 32=498659208008 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 92 316, harmonic i)=7148931435659 :=
  append_harmonic 284 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 316 32=402303242505 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 92 348, harmonic i)=7551234678164 :=
  append_harmonic 316 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 348 32=309694300155 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 92 380, harmonic i)=7860928978319 :=
  append_harmonic 348 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 380 32=270977556375 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 92 412, harmonic i)=8131906534694 :=
  append_harmonic 380 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 412 14=110833716757 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 92 426, harmonic i)=8242740251451 :=
  append_harmonic 412 14 harmonicPrefix9 (by decide) part10

theorem harmonic_exact : (∑ i∈Ico 92 426,harmonic i)=8242740251451 :=
  harmonicPrefix10

def spatialLimit (h : ℕ) : ℕ := 100653814130

theorem positive_height {h : ℕ} (first : 911≤ h) (last : h<916) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 1785/scale:ℕ):ℤ) -
      ((8242740251451+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 368 scale+139089633554 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H911
