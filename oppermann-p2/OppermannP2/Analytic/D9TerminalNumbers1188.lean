import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1188
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff523
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1188. -/

namespace OppermannP2.D9Terminal.H1188

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1188

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff523.output

private def lowerLane : ℕ := packedLowerTail% physical, 4840
private def topLane : ℕ := packedUpperTail% physical, 7069

def rough (h : ℕ) : ℕ := roughRead lowerLane 4840 h
def top (h : ℕ) : ℕ := topRead topLane 7069 h 2310 557

theorem rough_checked {h : ℕ} (last : h<1191) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1191) :
    (∑ i∈Ico 557 578,markedBitWords (expandQuarter physical) (offset h) 523 2310 i) ≤ top h :=
  top_le (start:=7069) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal523Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint523
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-523 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal523Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 523=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint523

open Lean Elab Term in
elab "terminal523Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper523 : ℕ := terminal523Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 523 2310 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-130]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-130]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper523⟩ 523 2310 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper523 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper523⟩ 523 2310 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 130 start,harmonic i)=a) (room : 130≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 130 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 130 32=1455518241228 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 130 162, harmonic i)=1455518241228 :=
  (harmonicGroup_eq 130 32).trans part0

private theorem part1 : harmonicGroup 162 32=1146302698980 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 130 194, harmonic i)=2601820940208 :=
  append_harmonic 162 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 194 32=919699284018 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 130 226, harmonic i)=3521520224226 :=
  append_harmonic 194 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 226 32=772853163574 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 130 258, harmonic i)=4294373387800 :=
  append_harmonic 226 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 258 32=678399427586 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 130 290, harmonic i)=4972772815386 :=
  append_harmonic 258 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 290 32=609579729330 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 130 322, harmonic i)=5582352544716 :=
  append_harmonic 290 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 322 32=540905330031 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 130 354, harmonic i)=6123257874747 :=
  append_harmonic 322 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 354 32=467976055257 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 130 386, harmonic i)=6591233930004 :=
  append_harmonic 354 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 386 32=401471887857 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 130 418, harmonic i)=6992705817861 :=
  append_harmonic 386 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 418 32=350485405147 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 130 450, harmonic i)=7343191223008 :=
  append_harmonic 418 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 450 32=280661485934 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 130 482, harmonic i)=7623852708942 :=
  append_harmonic 450 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 482 32=233175311172 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 130 514, harmonic i)=7857028020114 :=
  append_harmonic 482 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 514 32=212295575518 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 130 546, harmonic i)=8069323595632 :=
  append_harmonic 514 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 546 11=66219505699 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 130 557, harmonic i)=8135543101331 :=
  append_harmonic 546 11 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 130 557,harmonic i)=8135543101331 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1188)) 44740298656+427

theorem positive_height {h : ℕ} (first : 1188≤ h) (last : h<1191) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2310/scale:ℕ):ℤ) -
      ((8135543101331+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 523 scale+35614908538 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1188
