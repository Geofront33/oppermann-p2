import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3491
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1410
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3491. -/

namespace OppermannP2.D9Terminal.H3491

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3491

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1410.output

private def lowerLane : ℕ := packedLowerTail% physical, 112
private def topLane : ℕ := packedUpperTail% physical, 6965

def rough (h : ℕ) : ℕ := roughRead lowerLane 112 h
def top (h : ℕ) : ℕ := topRead topLane 6965 h 6934 1713

theorem rough_checked {h : ℕ} (last : h<3555) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3555) :
    (∑ i∈Ico 1713 1734,markedBitWords (expandQuarter physical) (offset h) 1410 6934 i) ≤ top h :=
  top_le (start:=6965) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1410Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1410
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1410 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1410Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1410=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1410

open Lean Elab Term in
elab "terminal1410Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1410 : ℕ := terminal1410Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1410 6934 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-352]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-352]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1410⟩ 1410 6934 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1410 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1410⟩ 1410 6934 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 352 start,harmonic i)=a) (room : 352≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 352 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 352 32=598561639847 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 352 384, harmonic i)=598561639847 :=
  (harmonicGroup_eq 352 32).trans part0

private theorem part1 : harmonicGroup 384 32=547323190309 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 352 416, harmonic i)=1145884830156 :=
  append_harmonic 384 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 416 32=495171316872 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 352 448, harmonic i)=1641056147028 :=
  append_harmonic 416 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 448 32=450232246018 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 352 480, harmonic i)=2091288393046 :=
  append_harmonic 448 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 480 32=411143795319 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 352 512, harmonic i)=2502432188365 :=
  append_harmonic 480 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 512 32=376825594771 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 352 544, harmonic i)=2879257783136 :=
  append_harmonic 512 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 544 32=346499100229 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 352 576, harmonic i)=3225756883365 :=
  append_harmonic 544 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 576 32=320203875108 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 352 608, harmonic i)=3545960758473 :=
  append_harmonic 576 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 608 32=297124468065 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 352 640, harmonic i)=3843085226538 :=
  append_harmonic 608 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 640 32=276653254616 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 352 672, harmonic i)=4119738481154 :=
  append_harmonic 640 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 672 32=258484545430 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 352 704, harmonic i)=4378223026584 :=
  append_harmonic 672 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 704 32=242385144266 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 352 736, harmonic i)=4620608170850 :=
  append_harmonic 704 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 736 32=228191290618 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 352 768, harmonic i)=4848799461468 :=
  append_harmonic 736 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 768 32=215779196007 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 352 800, harmonic i)=5064578657475 :=
  append_harmonic 768 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 800 32=205031331137 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 352 832, harmonic i)=5269609988612 :=
  append_harmonic 800 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 832 32=195966577342 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 352 864, harmonic i)=5465576565954 :=
  append_harmonic 832 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 864 32=188494624416 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 352 896, harmonic i)=5654071190370 :=
  append_harmonic 864 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 896 32=181957648423 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 352 928, harmonic i)=5836028838793 :=
  append_harmonic 896 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 928 32=175897604931 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 352 960, harmonic i)=6011926443724 :=
  append_harmonic 928 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 960 32=169125497598 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 352 992, harmonic i)=6181051941322 :=
  append_harmonic 960 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 992 32=161229491179 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 352 1024, harmonic i)=6342281432501 :=
  append_harmonic 992 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 1024 32=153678215916 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 352 1056, harmonic i)=6495959648417 :=
  append_harmonic 1024 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1056 32=146444817994 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 352 1088, harmonic i)=6642404466411 :=
  append_harmonic 1056 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1088 32=139452187126 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 352 1120, harmonic i)=6781856653537 :=
  append_harmonic 1088 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1120 32=132700592670 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 352 1152, harmonic i)=6914557246207 :=
  append_harmonic 1120 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1152 32=126119616278 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 352 1184, harmonic i)=7040676862485 :=
  append_harmonic 1152 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1184 32=119721776814 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 352 1216, harmonic i)=7160398639299 :=
  append_harmonic 1184 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1216 32=113536326975 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 352 1248, harmonic i)=7273934966274 :=
  append_harmonic 1216 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1248 32=109840812598 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 352 1280, harmonic i)=7383775778872 :=
  append_harmonic 1248 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1280 32=106814303869 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 352 1312, harmonic i)=7490590082741 :=
  append_harmonic 1280 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1312 32=99926291322 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 352 1344, harmonic i)=7590516374063 :=
  append_harmonic 1312 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1344 32=92241443289 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 352 1376, harmonic i)=7682757817352 :=
  append_harmonic 1344 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1376 32=84627949693 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 352 1408, harmonic i)=7767385767045 :=
  append_harmonic 1376 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1408 32=77015875283 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 352 1440, harmonic i)=7844401642328 :=
  append_harmonic 1408 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1440 32=72445954828 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 352 1472, harmonic i)=7916847597156 :=
  append_harmonic 1440 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1472 32=71112760959 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 352 1504, harmonic i)=7987960358115 :=
  append_harmonic 1472 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1504 32=69867172261 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 352 1536, harmonic i)=8057827530376 :=
  append_harmonic 1504 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1536 32=68729916189 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 352 1568, harmonic i)=8126557446565 :=
  append_harmonic 1536 32 harmonicPrefix36 (by decide) part37

private theorem part38 : harmonicGroup 1568 32=67728640432 := by decide +kernel

private theorem harmonicPrefix38 : (∑ i∈Ico 352 1600, harmonic i)=8194286086997 :=
  append_harmonic 1568 32 harmonicPrefix37 (by decide) part38

private theorem part39 : harmonicGroup 1600 32=66921108297 := by decide +kernel

private theorem harmonicPrefix39 : (∑ i∈Ico 352 1632, harmonic i)=8261207195294 :=
  append_harmonic 1600 32 harmonicPrefix38 (by decide) part39

private theorem part40 : harmonicGroup 1632 32=66259775475 := by decide +kernel

private theorem harmonicPrefix40 : (∑ i∈Ico 352 1664, harmonic i)=8327466970769 :=
  append_harmonic 1632 32 harmonicPrefix39 (by decide) part40

private theorem part41 : harmonicGroup 1664 32=65880508370 := by decide +kernel

private theorem harmonicPrefix41 : (∑ i∈Ico 352 1696, harmonic i)=8393347479139 :=
  append_harmonic 1664 32 harmonicPrefix40 (by decide) part41

private theorem part42 : harmonicGroup 1696 17=34591541903 := by decide +kernel

private theorem harmonicPrefix42 : (∑ i∈Ico 352 1713, harmonic i)=8427939021042 :=
  append_harmonic 1696 17 harmonicPrefix41 (by decide) part42

theorem harmonic_exact : (∑ i∈Ico 352 1713,harmonic i)=8427939021042 :=
  harmonicPrefix42

def spatialLimit (h : ℕ) : ℕ := if h<3503 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3491≤ h) (last : h<3555) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 6934/scale:ℕ):ℤ) -
      ((8427939021042+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1410 scale+109651086721 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3491
