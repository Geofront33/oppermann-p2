import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2184
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff882
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2184. -/

namespace OppermannP2.D9Terminal.H2184

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2184

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff882.output

private def lowerLane : ℕ := packedLowerTail% physical, 2790
private def topLane : ℕ := packedUpperTail% physical, 7027

def rough (h : ℕ) : ℕ := roughRead lowerLane 2790 h
def top (h : ℕ) : ℕ := topRead topLane 7027 h 4320 1059

theorem rough_checked {h : ℕ} (last : h<2216) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2216) :
    (∑ i∈Ico 1059 1080,markedBitWords (expandQuarter physical) (offset h) 882 4320 i) ≤ top h :=
  top_le (start:=7027) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal882Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint882
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-882 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal882Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 882=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint882

open Lean Elab Term in
elab "terminal882Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper882 : ℕ := terminal882Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 882 4320 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-220]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-220]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper882⟩ 882 4320 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper882 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper882⟩ 882 4320 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 220 start,harmonic i)=a) (room : 220≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 220 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 220 32=927606505368 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 220 252, harmonic i)=927606505368 :=
  (harmonicGroup_eq 220 32).trans part0

private theorem part1 : harmonicGroup 252 32=800754879967 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 220 284, harmonic i)=1728361385335 :=
  append_harmonic 252 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 284 32=688563190880 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 220 316, harmonic i)=2416924576215 :=
  append_harmonic 284 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 316 32=598134585771 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 220 348, harmonic i)=3015059161986 :=
  append_harmonic 316 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 348 32=525020503008 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 220 380, harmonic i)=3540079664994 :=
  append_harmonic 348 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 380 32=466104586170 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 220 412, harmonic i)=4006184251164 :=
  append_harmonic 380 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 412 32=417583168433 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 220 444, harmonic i)=4423767419597 :=
  append_harmonic 412 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 444 32=377756915129 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 220 476, harmonic i)=4801524334726 :=
  append_harmonic 444 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 476 32=345587937971 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 220 508, harmonic i)=5147112272697 :=
  append_harmonic 476 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 508 32=320515466493 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 220 540, harmonic i)=5467627739190 :=
  append_harmonic 508 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 540 32=301663100638 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 220 572, harmonic i)=5769290839828 :=
  append_harmonic 540 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 572 32=285476718031 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 220 604, harmonic i)=6054767557859 :=
  append_harmonic 572 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 604 32=266834631100 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 220 636, harmonic i)=6321602188959 :=
  append_harmonic 604 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 636 32=247113496610 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 220 668, harmonic i)=6568715685569 :=
  append_harmonic 636 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 668 32=228646577497 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 220 700, harmonic i)=6797362263066 :=
  append_harmonic 668 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 700 32=211135180919 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 220 732, harmonic i)=7008497443985 :=
  append_harmonic 700 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 732 32=194349656960 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 220 764, harmonic i)=7202847100945 :=
  append_harmonic 732 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 764 32=180503327094 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 220 796, harmonic i)=7383350428039 :=
  append_harmonic 764 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 796 32=170946644588 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 220 828, harmonic i)=7554297072627 :=
  append_harmonic 796 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 828 32=151866256859 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 220 860, harmonic i)=7706163329486 :=
  append_harmonic 828 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 860 32=131968730036 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 220 892, harmonic i)=7838132059522 :=
  append_harmonic 860 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 892 32=118125023188 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 220 924, harmonic i)=7956257082710 :=
  append_harmonic 892 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 924 32=114520816098 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 220 956, harmonic i)=8070777898808 :=
  append_harmonic 924 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 956 32=111587670451 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 220 988, harmonic i)=8182365569259 :=
  append_harmonic 956 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 988 32=109090543195 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 220 1020, harmonic i)=8291456112454 :=
  append_harmonic 988 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1020 32=106498330477 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 220 1052, harmonic i)=8397954442931 :=
  append_harmonic 1020 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1052 7=22637628282 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 220 1059, harmonic i)=8420592071213 :=
  append_harmonic 1052 7 harmonicPrefix25 (by decide) part26

theorem harmonic_exact : (∑ i∈Ico 220 1059,harmonic i)=8420592071213 :=
  harmonicPrefix26

def spatialLimit (h : ℕ) : ℕ := if h<2196 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2184≤ h) (last : h<2216) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4320/scale:ℕ):ℤ) -
      ((8420592071213+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 882 scale+130139282189 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2184
