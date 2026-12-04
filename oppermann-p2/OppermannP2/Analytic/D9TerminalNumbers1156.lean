import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels1156
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff467
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1156. -/

namespace OppermannP2.D9Terminal.H1156

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1156

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff467.output

private def lowerLane : ℕ := packedLowerTail% physical, 4886
private def topLane : ℕ := packedUpperTail% physical, 7083

def rough (h : ℕ) : ℕ := roughRead lowerLane 4886 h
def top (h : ℕ) : ℕ := topRead topLane 7083 h 2280 549

theorem rough_checked {h : ℕ} (last : h<1168) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1168) :
    (∑ i∈Ico 549 570,markedBitWords (expandQuarter physical) (offset h) 467 2280 i) ≤ top h :=
  top_le (start:=7083) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal467Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint467
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-467 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal467Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 467=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint467

open Lean Elab Term in
elab "terminal467Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper467 : ℕ := terminal467Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 467 2280 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-116]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-116]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper467⟩ 467 2280 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper467 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper467⟩ 467 2280 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 116 start,harmonic i)=a) (room : 116≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 116 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 116 32=1621824760241 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 116 148, harmonic i)=1621824760241 :=
  (harmonicGroup_eq 116 32).trans part0

private theorem part1 : harmonicGroup 148 32=1246831718887 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 116 180, harmonic i)=2868656479128 :=
  append_harmonic 148 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 180 32=969959971778 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 116 212, harmonic i)=3838616450906 :=
  append_harmonic 180 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 212 32=783014976949 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 116 244, harmonic i)=4621631427855 :=
  append_harmonic 212 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 244 32=655467983430 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 116 276, harmonic i)=5277099411285 :=
  append_harmonic 244 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 276 32=574938304935 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 116 308, harmonic i)=5852037716220 :=
  append_harmonic 276 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 308 32=511706334676 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 116 340, harmonic i)=6363744050896 :=
  append_harmonic 308 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 340 32=442652262645 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 116 372, harmonic i)=6806396313541 :=
  append_harmonic 340 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 372 32=379962604963 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 116 404, harmonic i)=7186358918504 :=
  append_harmonic 372 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 404 32=321483593229 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 116 436, harmonic i)=7507842511733 :=
  append_harmonic 404 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 436 32=263329852587 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 116 468, harmonic i)=7771172364320 :=
  append_harmonic 436 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 468 32=223459301248 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 116 500, harmonic i)=7994631665568 :=
  append_harmonic 468 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 500 32=212448700971 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 116 532, harmonic i)=8207080366539 :=
  append_harmonic 500 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 532 17=109095393003 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 116 549, harmonic i)=8316175759542 :=
  append_harmonic 532 17 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 116 549,harmonic i)=8316175759542 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := 84892337745

theorem positive_height {h : ℕ} (first : 1156≤ h) (last : h<1168) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2280/scale:ℕ):ℤ) -
      ((8316175759542+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 467 scale+130287631562 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1156
