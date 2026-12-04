import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels1144
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff462
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1144. -/

namespace OppermannP2.D9Terminal.H1144

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1144

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff462.output

private def lowerLane : ℕ := packedLowerTail% physical, 4914
private def topLane : ℕ := packedUpperTail% physical, 7087

def rough (h : ℕ) : ℕ := roughRead lowerLane 4914 h
def top (h : ℕ) : ℕ := topRead topLane 7087 h 2254 543

theorem rough_checked {h : ℕ} (last : h<1154) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1154) :
    (∑ i∈Ico 543 564,markedBitWords (expandQuarter physical) (offset h) 462 2254 i) ≤ top h :=
  top_le (start:=7087) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal462Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint462
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-462 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal462Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 462=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint462

open Lean Elab Term in
elab "terminal462Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper462 : ℕ := terminal462Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 462 2254 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-115]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-115]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper462⟩ 462 2254 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper462 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper462⟩ 462 2254 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 115 start,harmonic i)=a) (room : 115≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 115 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 115 32=1647913987705 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 115 147, harmonic i)=1647913987705 :=
  (harmonicGroup_eq 115 32).trans part0

private theorem part1 : harmonicGroup 147 32=1252158201533 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 115 179, harmonic i)=2900072189238 :=
  append_harmonic 147 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 179 32=972645945678 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 115 211, harmonic i)=3872718134916 :=
  append_harmonic 179 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 211 32=784506261378 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 115 243, harmonic i)=4657224396294 :=
  append_harmonic 211 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 243 32=657178245236 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 115 275, harmonic i)=5314402641530 :=
  append_harmonic 243 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 275 32=577546829299 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 115 307, harmonic i)=5891949470829 :=
  append_harmonic 275 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 307 32=512076823074 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 115 339, harmonic i)=6404026293903 :=
  append_harmonic 307 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 339 32=441682947096 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 115 371, harmonic i)=6845709240999 :=
  append_harmonic 339 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 371 32=378153806041 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 115 403, harmonic i)=7223863047040 :=
  append_harmonic 371 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 403 32=318523363072 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 115 435, harmonic i)=7542386410112 :=
  append_harmonic 403 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 435 32=258624528837 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 115 467, harmonic i)=7801010938949 :=
  append_harmonic 435 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 467 32=224462505063 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 115 499, harmonic i)=8025473444012 :=
  append_harmonic 467 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 499 32=213540872685 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 115 531, harmonic i)=8239014316697 :=
  append_harmonic 499 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 531 12=77520121150 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 115 543, harmonic i)=8316534437847 :=
  append_harmonic 531 12 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 115 543,harmonic i)=8316534437847 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := 85943976848

theorem positive_height {h : ℕ} (first : 1144≤ h) (last : h<1154) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2254/scale:ℕ):ℤ) -
      ((8316534437847+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 462 scale+131102771406 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1144
