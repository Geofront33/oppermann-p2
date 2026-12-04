import OppermannP2.HalfTerminalQuadraticOrdinaryPackedFullScan
import OppermannP2.HalfTerminalQuadraticPackedWindow

/-!
All head quotes in one sieve stage observe the same hard and marked columns.
A packed upper envelope checks both columns once on their common address window.
Coverage of the individual row bands is certified separately from that state check.
-/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view)
open OrdinaryPackedRuns (PackedState FullQuadraticPlan scanReadsFullQuadratic scanReadsFullQuadratic_sound)
open Rebate800RightEndpoints (BandColumn Endpoint checkCoverAt)
open Rebate800Schedule (headSlot)
open private firstHeadScore from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps
open private little from OppermannP2.HalfTerminalQuadraticRebate800BandTape

set_option Elab.async false
set_option maxRecDepth 60000

noncomputable section

structure PackedHeadCaps where
  first : ℕ
  length : ℕ
  hard : ℕ
  marked : ℕ

private def PackedHeadCaps.covers (caps : PackedHeadCaps) (point : Endpoint) : Bool :=
  let i := point.address - caps.first
  decide (caps.first ≤ point.address ∧ i < caps.length ∧
    (digit caps.hard i : ℤ) ≤ point.hard ∧ view caps.marked i ≤ point.mark)

def PackedHeadCaps.coverStage (caps : PackedHeadCaps) (columns : ℕ → BandColumn) (slot : ℕ) : Bool :=
  (List.range 8).all fun j =>
    let k := firstHeadScore slot + j
    if k < 8193 ∧ headSlot k = slot then
      (columns k).bands.all fun band => caps.covers band.point
    else true

private def below (length word upper : ℕ) : Bool :=
  min158 length word upper == some word

private theorem digit_le_of_below {length word upper i : ℕ} (inside : i < length)
    (checked : below length word upper = true) : digit word i ≤ digit upper i := by
  have equal : min158 length word upper = some word := beq_iff_eq.mp checked
  rw [min158_eq] at equal
  exact min_eq_left_iff.mp (guardedMin_get equal inside).symm

def PackedHeadCaps.checkWords (caps : PackedHeadCaps) (state : PackedState) : Bool :=
  below caps.length (windowWord caps.first caps.length state.hardWords.a) caps.hard &&
  below caps.length (windowWord caps.first caps.length (state.marks 0 true)) caps.marked

private theorem PackedHeadCaps.dominates {caps : PackedHeadCaps} {point : Endpoint} {state : PackedState}
    (covers : caps.covers point = true) (checked : caps.checkWords state = true) :
    point.Dominates state.read := by
  let i := point.address - caps.first
  obtain ⟨left, inside, capHard, capMark⟩ := of_decide_eq_true covers
  obtain ⟨hardOK, markOK⟩ := Bool.and_eq_true_iff.mp checked
  have address : caps.first + i = point.address := Nat.add_sub_of_le left
  have hard := digit_le_of_below inside hardOK
  have marked := digit_le_of_below inside markOK
  rw [windowWord_digit _ _ _ inside, address] at hard marked
  constructor
  · change (digit state.hardWords.a point.address : ℤ) ≤ point.hard
    exact (Int.ofNat_le.mpr hard).trans capHard
  · change view (state.marks 0 true) point.address ≤ point.mark
    exact (Int.sub_le_sub_right (Int.ofNat_le.mpr marked) _).trans capMark

theorem PackedHeadCaps.checkHead {caps : PackedHeadCaps} {columns : ℕ → BandColumn} {slot : ℕ}
    {state : PackedState} (covers : caps.coverStage columns slot = true)
    (checked : caps.checkWords state = true) : checkHead columns slot state.read = true := by
  apply List.all_eq_true.mpr
  intro j included
  have covering := List.all_eq_true.mp covers j included
  dsimp only
  split
  · rename_i active
    simp only [ite_eq_left active] at covering
    apply List.all_eq_true.mpr
    intro band used
    exact decide_eq_true (caps.dominates (List.all_eq_true.mp covering band used) checked)
  · rfl

def checkPackedHead (guard : ℕ) (caps : ℕ → PackedHeadCaps) (ranges : ℕ → List Range)
    (slot : ℕ) (state : PackedState) : Bool :=
  (caps slot).checkWords state && checkTail guard ranges slot state.read

theorem certified_block_packed_head {guard start : ℕ} {plans : List FullQuadraticPlan}
    {input output : PackedState} {columns : ℕ → BandColumn} {caps : ℕ → PackedHeadCaps} {ranges : ℕ → List Range}
    (checked : scanReadsFullQuadratic (checkPackedHead guard caps ranges) start input plans = some output)
    (covers : ∀ j, start < j → j ≤ start + plans.length → (caps j).coverStage columns j = true)
    (head : ∀ k, 1600 ≤ k → k < 8193 → start < headSlot k →
      headSlot k ≤ start + plans.length → checkCoverAt guard k 0 (columns k).bands = true)
    (tail : checkRouting ranges = true) : CertifiedBlock guard start (start + plans.length) input output := by
  intro known
  constructor
  · intro n i band A side slot low high
    obtain ⟨large, fit, scope⟩ := row_inputs band
    obtain ⟨state, physical, accepted⟩ :=
      (scanReadsFullQuadratic_sound checked large fit band scope side (known large fit band scope side)).2
        slot (by omega) (by omega)
    obtain ⟨heads, tails⟩ := Bool.and_eq_true_iff.mp accepted
    exact ⟨state.read, physical, Evidence.of_check
      (fun k a b atSlot => head k a b (by omega) (by omega)) tail
      (Bool.and_eq_true_iff.mpr ⟨PackedHeadCaps.checkHead (covers slot (by omega) (by omega)) heads, tails⟩)⟩
  · intro n A lo hi large fit band upper side
    exact (scanReadsFullQuadratic_sound checked large fit band upper side (known large fit band upper side)).1

#print axioms PackedHeadCaps.checkHead
#print axioms certified_block_packed_head

/-- Build a proposed cap for the listed head scores. The kernel separately
checks that this cap dominates the actual words and implies every row-band cap. -/
elab "ordinaryPackedHeadCaps% " start:num ", " count:num : term => do
  let path := "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-head-bands.bin"
  let data ← IO.FS.readBinFile path
  let start := start.getNat
  let stop := start+count.getNat
  unless 1600 ≤ start && stop ≤ 8193 do
    Lean.throwError "invalid packed-head score range"
  let mut caps : Std.TreeMap ℕ (ℕ × ℕ) := {}
  let mut first := 65536
  let mut last := 0
  let mut cursor := 0
  for score in [1600:stop] do
    unless cursor+4 ≤ data.size && little data cursor 2 == score do
      Lean.throwError "bad packed-head score {score}"
    let size := little data (cursor+2) 2
    cursor := cursor+4
    unless 0 < size && size ≤ 544 && cursor+22*size ≤ data.size do
      Lean.throwError "invalid packed-head band count at score {score}"
    if start ≤ score then
      for index in [:size] do
        let pos := cursor+22*index
        let address := little data (pos+4) 2
        let hard := little data (pos+6) 8
        let signedMark := little data (pos+14) 8
        unless hard < 2^63 do
          Lean.throwError "negative hard cap at address {address}"
        let marked := if signedMark < 2^63 then 2^72 + signedMark else 2^72 + signedMark - 2^64
        let (previousHard, previousMarked) := (caps.get? address).getD (2^158-1, 2^158-1)
        caps := caps.insert address (min previousHard hard, min previousMarked marked)
        first := min first address
        last := max last address
    cursor := cursor+22*size
  let length := (last+1)-first
  let mut hard := 0
  let mut marked := 0
  for offset in [:length] do
    let address := first+length-1-offset
    let (hardHere, markedHere) := (caps.get? address).getD (2^158-1, 2^158-1)
    hard := (hard <<< 160) + hardHere
    marked := (marked <<< 160) + markedHere
  return Lean.mkAppN (Lean.mkConst ``PackedHeadCaps.mk) <|
    #[Lean.mkRawNatLit first, Lean.mkRawNatLit length, Lean.mkRawNatLit hard, Lean.mkRawNatLit marked]


end
end OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

