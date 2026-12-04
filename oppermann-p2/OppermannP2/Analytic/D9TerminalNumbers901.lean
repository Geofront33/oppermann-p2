import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels901
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff364
import LegendreP2.ProofNumeral

/-! Directed integer readouts for a band starting at height 901. -/

namespace OppermannP2.D9Terminal.H901

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels901

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff364.output

private def lowerLane : ℕ := packedLowerTail% physical, 5410
private def topLane : ℕ := packedUpperTail% physical, 7095

def rough (h : ℕ) : ℕ := roughRead lowerLane 5410 h
def top (h : ℕ) : ℕ := topRead topLane 7095 h 1765 421

theorem rough_checked {h : ℕ} (last : h<906) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<906) :
    (∑ i∈Ico 421 442,markedBitWords (expandQuarter physical) (offset h) 364 1765 i) ≤ top h :=
  top_le (start:=7095) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal364Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint364
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-364 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal364Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 364=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint364

open Lean Elab Term in
elab "terminal364Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper364 : ℕ := terminal364Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 364 1765 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-91]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-91]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper364⟩ 364 1765 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper364 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper364⟩ 364 1765 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 91 start,harmonic i)=a) (room : 91≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 91 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 91 32=2037405494942 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 91 123, harmonic i)=2037405494942 :=
  (harmonicGroup_eq 91 32).trans part0

private theorem part1 : harmonicGroup 123 32=1423982511565 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 91 155, harmonic i)=3461388006507 :=
  append_harmonic 123 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 155 32=1061904819498 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 91 187, harmonic i)=4523292826005 :=
  append_harmonic 155 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 187 32=842177154816 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 91 219, harmonic i)=5365469980821 :=
  append_harmonic 187 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 219 32=717011575548 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 91 251, harmonic i)=6082481556369 :=
  append_harmonic 219 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 251 32=604493272917 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 91 283, harmonic i)=6686974829286 :=
  append_harmonic 251 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 283 32=496998352537 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 91 315, harmonic i)=7183973181823 :=
  append_harmonic 283 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 315 32=398921074458 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 91 347, harmonic i)=7582894256281 :=
  append_harmonic 315 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 347 32=306466911902 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 91 379, harmonic i)=7889361168183 :=
  append_harmonic 347 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 379 32=271560049164 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 91 411, harmonic i)=8160921217347 :=
  append_harmonic 379 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 411 10=79630393619 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 91 421, harmonic i)=8240551610966 :=
  append_harmonic 411 10 harmonicPrefix9 (by decide) part10

theorem harmonic_exact : (∑ i∈Ico 91 421,harmonic i)=8240551610966 :=
  harmonicPrefix10

def spatialLimit (h : ℕ) : ℕ := 100566783212

theorem positive_height {h : ℕ} (first : 901≤ h) (last : h<906) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 1765/scale:ℕ):ℤ) -
      ((8240551610966+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 364 scale+131776367502 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H901
