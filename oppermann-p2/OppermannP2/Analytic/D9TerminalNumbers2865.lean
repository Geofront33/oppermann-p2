import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2865
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1157
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2865. -/

namespace OppermannP2.D9Terminal.H2865

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2865

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1157.output

private def lowerLane : ℕ := packedLowerTail% physical, 1392
private def topLane : ℕ := packedUpperTail% physical, 6993

def rough (h : ℕ) : ℕ := roughRead lowerLane 1392 h
def top (h : ℕ) : ℕ := topRead topLane 6993 h 5682 1400

theorem rough_checked {h : ℕ} (last : h<2915) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2915) :
    (∑ i∈Ico 1400 1421,markedBitWords (expandQuarter physical) (offset h) 1157 5682 i) ≤ top h :=
  top_le (start:=6993) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1157Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1157
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1157 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1157Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1157=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1157

open Lean Elab Term in
elab "terminal1157Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1157 : ℕ := terminal1157Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1157 5682 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-289]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-289]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1157⟩ 1157 5682 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1157 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1157⟩ 1157 5682 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 289 start,harmonic i)=a) (room : 289≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 289 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 289 32=726495112219 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 289 321, harmonic i)=726495112219 :=
  (harmonicGroup_eq 289 32).trans part0

private theorem part1 : harmonicGroup 321 32=644797469863 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 289 353, harmonic i)=1371292582082 :=
  append_harmonic 321 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 353 32=572305499452 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 289 385, harmonic i)=1943598081534 :=
  append_harmonic 353 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 385 32=511456465946 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 289 417, harmonic i)=2455054547480 :=
  append_harmonic 385 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 417 32=459655902627 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 289 449, harmonic i)=2914710450107 :=
  append_harmonic 417 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 449 32=415279563666 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 289 481, harmonic i)=3329990013773 :=
  append_harmonic 449 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 481 32=377960727819 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 289 513, harmonic i)=3707950741592 :=
  append_harmonic 481 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 513 32=345862491568 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 289 545, harmonic i)=4053813233160 :=
  append_harmonic 513 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 545 32=318151428163 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 289 577, harmonic i)=4371964661323 :=
  append_harmonic 545 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 577 32=294255763278 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 289 609, harmonic i)=4666220424601 :=
  append_harmonic 577 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 609 32=273787267919 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 289 641, harmonic i)=4940007692520 :=
  append_harmonic 609 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 641 32=256507553567 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 289 673, harmonic i)=5196515246087 :=
  append_harmonic 641 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 673 32=242290408281 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 289 705, harmonic i)=5438805654368 :=
  append_harmonic 673 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 705 32=230991243701 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 289 737, harmonic i)=5669796898069 :=
  append_harmonic 705 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 737 32=221309573200 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 289 769, harmonic i)=5891106471269 :=
  append_harmonic 737 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 769 32=212154892155 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 289 801, harmonic i)=6103261363424 :=
  append_harmonic 769 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 801 32=200851034044 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 289 833, harmonic i)=6304112397468 :=
  append_harmonic 801 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 833 32=189475966341 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 289 865, harmonic i)=6493588363809 :=
  append_harmonic 833 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 865 32=178627961283 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 289 897, harmonic i)=6672216325092 :=
  append_harmonic 865 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 897 32=168283219333 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 289 929, harmonic i)=6840499544425 :=
  append_harmonic 897 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 929 32=158290291996 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 289 961, harmonic i)=6998789836421 :=
  append_harmonic 929 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 961 32=148665784440 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 289 993, harmonic i)=7147455620861 :=
  append_harmonic 961 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 993 32=139435556901 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 289 1025, harmonic i)=7286891177762 :=
  append_harmonic 993 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1025 32=134082494563 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 289 1057, harmonic i)=7420973672325 :=
  append_harmonic 1025 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1057 32=127808749156 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 289 1089, harmonic i)=7548782421481 :=
  append_harmonic 1057 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1089 32=116447244665 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 289 1121, harmonic i)=7665229666146 :=
  append_harmonic 1089 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1121 32=105044212261 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 289 1153, harmonic i)=7770273878407 :=
  append_harmonic 1121 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1153 32=93835046558 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 289 1185, harmonic i)=7864108924965 :=
  append_harmonic 1153 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1185 32=88409139472 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 289 1217, harmonic i)=7952518064437 :=
  append_harmonic 1185 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1217 32=86475320524 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 289 1249, harmonic i)=8038993384961 :=
  append_harmonic 1217 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1249 32=84731298430 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 289 1281, harmonic i)=8123724683391 :=
  append_harmonic 1249 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1281 32=83258066710 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 289 1313, harmonic i)=8206982750101 :=
  append_harmonic 1281 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1313 32=82016387216 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 289 1345, harmonic i)=8288999137317 :=
  append_harmonic 1313 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1345 32=80977129470 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 289 1377, harmonic i)=8369976266787 :=
  append_harmonic 1345 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1377 23=57203827551 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 289 1400, harmonic i)=8427180094338 :=
  append_harmonic 1377 23 harmonicPrefix33 (by decide) part34

theorem harmonic_exact : (∑ i∈Ico 289 1400,harmonic i)=8427180094338 :=
  harmonicPrefix34

def spatialLimit (h : ℕ) : ℕ := if h<2877 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2865≤ h) (last : h<2915) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5682/scale:ℕ):ℤ) -
      ((8427180094338+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1157 scale+127517076002 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2865
