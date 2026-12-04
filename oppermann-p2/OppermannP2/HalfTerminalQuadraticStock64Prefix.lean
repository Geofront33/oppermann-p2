import OppermannP2.HalfTerminalQuadraticExtendedCover
import OppermannP2.HalfTerminalQuadraticRebate800WideHead

/-! Reuse the archived head by defining each price from its selected
endpoint. Each run needs only one address check at its first row. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open LegendreP2.Elementary (up)
open Rebate800RightEndpoints (BandColumn Endpoint)
open Rebate800WideRows (checkHeadQuote endpointOffer headColumn)
open Lean Elab Term
open private le_up_mul from LegendreP2.Elementary

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

private theorem lower_mono : Monotone (fun i => (rowAt i).lo) :=
  Fin.monotone_iff_le_succ.mpr (by decide +kernel)

private def packedLower : ℕ := 323946393057291931593217846098437963183306864997082656003915714374876121786699210458967218583032595794407475715826096554096092721593912653219715838556528412008433562348301773554547964457530004645672410675689360850010108031654296265767497897786366062965300947418323667913496828974862433511052215328759830655549817122622752519858637887376323834815538792346045134293382411236341747743225913694428278240690021880734852974519677599686564510664347470805168888511620951989803508003648

private def fastLower (i : Nat) : Nat := (packedLower >>> (16*i)) % 2^16

private theorem fastLower_correct : ∀ i : Fin 99, fastLower i.val = (rowAt i).lo := by
  decide +kernel

private structure Selection where
  stop : ℕ
  index : ℕ

private def select (i : ℕ) : List Selection → ℕ
  | [] => 0
  | run :: rest => if i < run.stop then run.index else select i rest

private def checkRuns (k : ℕ) (col : BandColumn) : ℕ → List Selection → Bool
  | start, [] => start == 99
  | start, run :: rest =>
    let low := fastLower start
    let address := (col.band run.index).point.address
    (start < run.stop) && (run.stop ≤ 99) && (run.index < col.size) &&
      (feeAddress low k 0 ≤ address) && (address ≤ terminalHigh) &&
      checkRuns k col run.stop rest

private theorem eligible_of_runs {k start : ℕ} {col : BandColumn} {runs : List Selection}
    {i : Fin 99} (checked : checkRuns k col start runs = true) (first : start ≤ i.val) :
    let j := select i.val runs
    j < col.size ∧ feeAddress (rowAt i).lo k 0 ≤ (col.band j).point.address ∧
      (col.band j).point.address ≤ terminalHigh := by
  induction runs generalizing start with
  | nil =>
    have last : start = 99 := beq_iff_eq.mp checked
    omega
  | cons run rest ih =>
    simp only [checkRuns, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨a_lt, stop_le⟩, inside⟩, right⟩, readable⟩, following⟩ := checked
    by_cases before : i.val < run.stop
    · let a := Fin.ofNat 99 start
      have atStart : a.val = start := Nat.mod_eq_of_lt (by omega)
      have ordered : a ≤ i := by change a.val ≤ i.val; rw [atStart]; exact first
      have correct : fastLower start = (rowAt a).lo := by
        rw [← atStart]
        exact fastLower_correct a
      rw [correct] at right
      have low := lower_mono ordered
      change (rowAt a).lo ≤ (rowAt i).lo at low
      have addrLe : feeAddress (rowAt i).lo k 0 ≤ feeAddress (rowAt a).lo k 0 := by
        unfold feeAddress
        omega
      simpa only [select, ite_eq_left before] using
        (show run.index < col.size ∧ _ from ⟨inside, addrLe.trans right, readable⟩)
    · simpa only [select, ite_eq_right before] using ih following (by omega)

private def prefixFirst : ℕ := 1600
private def prefixCount : ℕ := 4033

elab "stock64PrefixRuns%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing stock prefix source directory"
  let archive := source / ".." /
    "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64"
  let child ← IO.Process.spawn {
    cmd := "zstd", args := #["-q", "-d", "-c", (archive / "prefix-indices.bin.zst").toString],
    stdin := .null, stdout := .piped
  }
  let data ← (IO.FS.Stream.ofHandle child.stdout).readBinToEnd
  unless (← child.wait) == 0 && data.size == 99 * prefixCount * 2 do
    throwError "invalid stock prefix endpoint table"
  let getIndex (i k : Nat) :=
    let offset := 2 * (i * prefixCount + k)
    data[offset]!.toNat + 256 * data[offset+1]!.toNat
  let mut patterns : Array (Array (Nat × Nat)) := #[]
  let mut codes := 0
  for k in [:prefixCount] do
    let mut runs := #[]
    let mut index := getIndex 0 k
    for i in [1:99] do
      let next := getIndex i k
      if index != next then
        runs := runs.push (i,index)
        index := next
    runs := runs.push (99,index)
    let code := (patterns.findIdx? (· == runs)).getD patterns.size
    if code = patterns.size then patterns := patterns.push runs
    unless code < 256 do throwError "too many stock prefix patterns"
    codes := codes + (code <<< (8*k))
  let columns ← patterns.toList.mapM fun runs =>
    Meta.mkListLit (mkConst ``Selection)
      (runs.toList.map fun (stop,index) =>
        mkApp2 (mkConst ``Selection.mk) (mkRawNatLit stop) (mkRawNatLit index))
  let table ← Meta.mkArrayLit (mkApp (mkConst ``List [Level.zero]) (mkConst ``Selection)) columns
  Meta.mkAppM ``Prod.mk #[mkRawNatLit codes,table]

private def prefixData : Nat × Array (List Selection) := stock64PrefixRuns%

private def prefixRuns (j : ℕ) : List Selection :=
  prefixData.2[(prefixData.1 >>> (8*j)) % 256]!

private def prefixCheck (j : ℕ) : Bool :=
  match headColumn (prefixFirst+j) with
  | ⟨size, records⟩ => checkRuns (prefixFirst+j) ⟨size,records⟩ 0 (prefixRuns j)

private def CheckedRange (start stop : ℕ) : Prop :=
  ∀ j, start ≤ j → j < stop → prefixCheck j = true

private theorem checkedPage (start stop : ℕ)
    (check : (List.range' start (stop-start)).all prefixCheck = true) : CheckedRange start stop := by
  intro j low high
  exact List.all_eq_true.mp check j (List.mem_range'_1.mpr ⟨low, by omega⟩)

private theorem CheckedRange.append {start mid stop : ℕ}
    (left : CheckedRange start mid) (right : CheckedRange mid stop) : CheckedRange start stop := by
  intro j low high
  by_cases here : j < mid
  · exact left j low here
  · exact right j (by omega) high

private theorem page0 : CheckedRange 0 256 :=
  checkedPage 0 256 (by decide +kernel)

private theorem page1 : CheckedRange 256 512 :=
  checkedPage 256 512 (by decide +kernel)

private theorem page2 : CheckedRange 512 768 :=
  checkedPage 512 768 (by decide +kernel)

private theorem page3 : CheckedRange 768 1024 :=
  checkedPage 768 1024 (by decide +kernel)

private theorem page4 : CheckedRange 1024 1280 :=
  checkedPage 1024 1280 (by decide +kernel)

private theorem page5 : CheckedRange 1280 1536 :=
  checkedPage 1280 1536 (by decide +kernel)

private theorem page6 : CheckedRange 1536 1792 :=
  checkedPage 1536 1792 (by decide +kernel)

private theorem page7 : CheckedRange 1792 2048 :=
  checkedPage 1792 2048 (by decide +kernel)

private theorem page8 : CheckedRange 2048 2304 :=
  checkedPage 2048 2304 (by decide +kernel)

private theorem page9 : CheckedRange 2304 2560 :=
  checkedPage 2304 2560 (by decide +kernel)

private theorem page10 : CheckedRange 2560 2816 :=
  checkedPage 2560 2816 (by decide +kernel)

private theorem page11 : CheckedRange 2816 3072 :=
  checkedPage 2816 3072 (by decide +kernel)

private theorem page12 : CheckedRange 3072 3328 :=
  checkedPage 3072 3328 (by decide +kernel)

private theorem page13 : CheckedRange 3328 3584 :=
  checkedPage 3328 3584 (by decide +kernel)

private theorem page14 : CheckedRange 3584 3840 :=
  checkedPage 3584 3840 (by decide +kernel)

private theorem page15 : CheckedRange 3840 4033 :=
  checkedPage 3840 4033 (by decide +kernel)

private theorem prefixChecked : CheckedRange 0 prefixCount :=
  page0
    |>.append page1
    |>.append page2
    |>.append page3
    |>.append page4
    |>.append page5
    |>.append page6
    |>.append page7
    |>.append page8
    |>.append page9
    |>.append page10
    |>.append page11
    |>.append page12
    |>.append page13
    |>.append page14
    |>.append page15

def prefixIndex (i : Fin 99) (k : ℕ) : ℕ :=
  select i.val (prefixRuns (k-prefixFirst))

/-- The fee is calculated from the same endpoint that supplies physical
evidence, so eligibility suffices for every row selected by the run. -/
def prefixFee (i : Fin 99) (k : ℕ) : ℕ :=
  let r := rowAt i
  let point := ((headColumn k).band (prefixIndex i k)).point
  up (endpointOffer r.lo r.hi k point).toNat (r.hi-400)

theorem prefix_quote_checked (i : Fin 99) {k : ℕ} (first : 1600 ≤ k) (last : k < 5633) :
    checkHeadQuote (rowAt i).lo (rowAt i).hi k (prefixIndex i k) (prefixFee i k) = true := by
  have idx : k-prefixFirst < prefixCount := by unfold prefixFirst prefixCount; omega
  have checked := prefixChecked (k-prefixFirst) (Nat.zero_le _) idx
  have offset : prefixFirst + (k-prefixFirst) = k := by unfold prefixFirst; omega
  unfold prefixCheck at checked
  rw [offset] at checked
  have eta : (match headColumn k with
      | ⟨size, records⟩ => checkRuns k ⟨size,records⟩ 0 (prefixRuns (k-prefixFirst))) =
      checkRuns k (headColumn k) 0 (prefixRuns (k-prefixFirst)) := by
    cases headColumn k <;> rfl
  have h := eta ▸ checked
  obtain ⟨inside, right, readable⟩ := eligible_of_runs (i:=i) h (Nat.zero_le i.val)
  let r := rowAt i
  let point := ((headColumn k).band (prefixIndex i k)).point
  have bound : 0 < r.hi-400 := by have := rowAt_bounds i; dsimp [r]; omega
  unfold checkHeadQuote
  apply decide_eq_true
  refine ⟨inside, right, readable, ?_⟩
  change endpointOffer r.lo r.hi k point ≤ ((r.hi-400)*prefixFee i k:ℕ)
  have cap : endpointOffer r.lo r.hi k point ≤ (endpointOffer r.lo r.hi k point).toNat := by omega
  apply cap.trans
  unfold prefixFee
  rw [Nat.mul_comm (r.hi-400)]
  exact_mod_cast le_up_mul _ _ bound

#print axioms prefix_quote_checked

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
