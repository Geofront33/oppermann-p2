import OppermannP2.HalfTerminalQuadraticRebate800BandRead
import OppermannP2.HalfTerminalQuadraticRebate800CommonTail
import OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

/-! Each certificate block can read its own intermediate states. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

open Rebate800Budget (rowLo rowHi trimAt)
open Rebate800Schedule (count headSlot level recordedStage State headSlot_in)
open Rebate800FeeData (fees GuardedReadsAt commonTailCap checkCommonTailRange
  commonTailAt_of_checked_range commonTailCap_le_wide commonTailCap_le_unit row_tail_quote_of_bounds)
open Rebate800RightEndpoints (BandColumn checkBandSlice checked_band_column)
open Rebate800Routes (Run index)
open private firstHeadScore head_window from OppermannP2.HalfTerminalQuadraticRebate800HeadCaps

set_option Elab.async false
set_option maxRecDepth 50000

structure Range where
  lower : ℕ
  upper : ℕ
  offset : ℕ
  deriving DecidableEq

def Range.ofRun (run : Run) : Range :=
  ⟨run.bounds.lower, run.bounds.upper, run.offset⟩

def checkRouting (ranges : ℕ → List Range) : Bool :=
  Rebate800OrdinaryTwoRoutes.runs.all fun run => decide (Range.ofRun run ∈ ranges run.bounds.stage)

def checkHead (columns : ℕ → BandColumn) (slot : ℕ) (words : TerminalWords) : Bool :=
  (List.range 8).all fun j =>
    let k := firstHeadScore slot+j
    if k<8193 ∧ headSlot k=slot then (columns k).checkPoints words else true

def checkTail (guard : ℕ) (ranges : ℕ → List Range) (slot : ℕ) (words : TerminalWords) : Bool :=
  (ranges slot).all fun r => checkCommonTailRange guard r.lower (r.upper-r.lower) r.offset words

def check (guard : ℕ) (columns : ℕ → BandColumn) (ranges : ℕ → List Range)
    (slot : ℕ) (words : TerminalWords) : Bool :=
  checkHead columns slot words && checkTail guard ranges slot words

theorem head_points {columns : ℕ → BandColumn} {words : TerminalWords} {k : ℕ}
    (first : 1600≤k) (early : k<8193) (checked : checkHead columns (headSlot k) words = true) :
    (columns k).checkPoints words = true := by
  obtain ⟨lower,upper⟩ := head_window first early
  let j := k-firstHeadScore (headSlot k)
  have j_lt : j < 8 := by dsimp [j]; omega
  have score : firstHeadScore (headSlot k)+j=k := by dsimp [j]; omega
  have actual := List.all_eq_true.mp checked j (List.mem_range.mpr j_lt)
  change (if firstHeadScore (headSlot k)+j<8193 ∧ headSlot (firstHeadScore (headSlot k)+j)=headSlot k
    then (columns (firstHeadScore (headSlot k)+j)).checkPoints words else true) = true at actual
  rw [score, ite_eq_left (show k<8193 ∧ headSlot k=headSlot k from ⟨early,rfl⟩)] at actual
  exact actual

theorem tail_bound {guard : ℕ} {ranges : ℕ → List Range} {words : TerminalWords} {run : Run} {j : ℕ}
    (routing : checkRouting ranges = true) (used : run ∈ Rebate800OrdinaryTwoRoutes.runs)
    (low : run.bounds.lower≤j) (high : j<run.bounds.upper)
    (checked : checkTail guard ranges run.bounds.stage words = true) :
    rawOffer words (10435+j+run.offset) (1+run.offset) ≤
      commonTailCap guard j (words.hard.pos (10435+j+run.offset)) := by
  have routed := of_decide_eq_true (List.all_eq_true.mp routing run used)
  have ledger := List.all_eq_true.mp checked (Range.ofRun run) routed
  have top : j<run.bounds.lower+(run.bounds.upper-run.bounds.lower) := by omega
  exact commonTailAt_of_checked_range ledger low top

structure Evidence (guard slot : ℕ) (words : TerminalWords) : Prop where
  head : ∀ k, 1600≤k → k<8193 → headSlot k=slot → ∃ column : BandColumn,
    Rebate800RightEndpoints.checkCoverAt guard k 0 column.bands = true ∧ column.checkPoints words = true
  tail : ∀ run ∈ Rebate800OrdinaryTwoRoutes.runs, run.bounds.stage=slot →
    ∀ j, run.bounds.lower≤j → j<run.bounds.upper →
    rawOffer words (10435+j+run.offset) (1+run.offset) ≤
      commonTailCap guard j (words.hard.pos (10435+j+run.offset))

theorem Evidence.of_check {guard slot : ℕ} {words : TerminalWords}
    {columns : ℕ → BandColumn} {ranges : ℕ → List Range}
    (coverage : ∀ k, 1600≤k → k<8193 → headSlot k=slot →
      Rebate800RightEndpoints.checkCoverAt guard k 0 (columns k).bands = true)
    (routing : checkRouting ranges = true) (checked : check guard columns ranges slot words = true) :
    Evidence guard slot words := by
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp checked
  constructor
  · intro k first early atSlot
    refine ⟨columns k,coverage k first early atSlot,?_⟩
    exact head_points first early (atSlot ▸ head)
  · intro run used atSlot j low high
    exact tail_bound routing used low high (atSlot ▸ tail)

theorem guardedReads_of_stages {guard n : ℕ}
    (physical : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      ∀ slot ≤ count, ∃ words, State n A (rowLo i) slot words ∧ Evidence guard slot words) :
    GuardedReadsAt guard n := by
  intro i band A side k first inside
  by_cases early : k<8193
  · obtain ⟨words,state,checks⟩ := physical i band A side (headSlot k) (headSlot_in k)
    obtain ⟨column,covered,points⟩ := checks.head k first early rfl
    exact BandColumn.read early covered state points
  · have late := Nat.le_of_not_gt early
    obtain ⟨run,used,low,high,slot,score,offset⟩ := Rebate800OrdinaryTwoRoutes.locate late inside
    obtain ⟨words,state,checks⟩ := physical i band A side run.bounds.stage slot
    have base := checks.tail run used rfl _ low high
    let j := index i k
    let hard := words.hard.pos (10435+j+run.offset)
    have quote := row_tail_quote_of_bounds (guard:=guard) (words:=words) (offset:=run.offset) late inside
      ⟨fun a b => by
        rw [Rebate800Routes.widen_offer]
        exact (add_le_add base (le_refl (3*hard))).trans (commonTailCap_le_wide guard j hard ⟨a,b⟩),
       fun a => base.trans (commonTailCap_le_unit guard j hard a)⟩
    refine ⟨run.bounds.stage,run.offset,words,slot,score,offset,state,?_⟩
    rw [←(Rebate800Routes.geometry (offset:=run.offset) late inside).2]
    exact quote

#print axioms Evidence.of_check
#print axioms guardedReads_of_stages

end OppermannP2.HalfTerminalQuadratic.Rebate800StageReads
