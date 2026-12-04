import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1176
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff514
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1176. -/

namespace OppermannP2.D9Terminal.H1176

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1176

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff514.output

private def lowerLane : ℕ := packedLowerTail% physical, 4864
private def topLane : ℕ := packedUpperTail% physical, 7069

def rough (h : ℕ) : ℕ := roughRead lowerLane 4864 h
def top (h : ℕ) : ℕ := topRead topLane 7069 h 2287 551

theorem rough_checked {h : ℕ} (last : h<1179) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1179) :
    (∑ i∈Ico 551 572,markedBitWords (expandQuarter physical) (offset h) 514 2287 i) ≤ top h :=
  top_le (start:=7069) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal514Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint514
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-514 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal514Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 514=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint514

open Lean Elab Term in
elab "terminal514Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper514 : ℕ := terminal514Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 514 2287 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-128]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-128]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper514⟩ 514 2287 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper514 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper514⟩ 514 2287 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 128 start,harmonic i)=a) (room : 128≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 128 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 128 32=1488306147670 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 128 160, harmonic i)=1488306147670 :=
  (harmonicGroup_eq 128 32).trans part0

private theorem part1 : harmonicGroup 160 32=1157027117354 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 128 192, harmonic i)=2645333265024 :=
  append_harmonic 160 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 192 32=925980038632 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 128 224, harmonic i)=3571313303656 :=
  append_harmonic 192 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 224 32=775821363055 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 128 256, harmonic i)=4347134666711 :=
  append_harmonic 224 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 256 32=679701918100 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 128 288, harmonic i)=5026836584811 :=
  append_harmonic 256 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 288 32=608351281273 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 128 320, harmonic i)=5635187866084 :=
  append_harmonic 288 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 320 32=539622108246 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 128 352, harmonic i)=6174809974330 :=
  append_harmonic 320 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 352 32=466171851042 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 128 384, harmonic i)=6640981825372 :=
  append_harmonic 352 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 384 32=398842758259 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 128 416, harmonic i)=7039824583631 :=
  append_harmonic 384 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 416 32=348135742810 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 128 448, harmonic i)=7387960326441 :=
  append_harmonic 416 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 448 32=275519248963 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 128 480, harmonic i)=7663479575404 :=
  append_harmonic 448 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 480 32=232454592628 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 128 512, harmonic i)=7895934168032 :=
  append_harmonic 480 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 512 32=211654369140 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 128 544, harmonic i)=8107588537172 :=
  append_harmonic 512 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 544 7=42272553160 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 128 551, harmonic i)=8149861090332 :=
  append_harmonic 544 7 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 128 551,harmonic i)=8149861090332 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1176)) 43385658448+423

theorem positive_height {h : ℕ} (first : 1176≤ h) (last : h<1179) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2287/scale:ℕ):ℤ) -
      ((8149861090332+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 514 scale+41301189083 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1176
