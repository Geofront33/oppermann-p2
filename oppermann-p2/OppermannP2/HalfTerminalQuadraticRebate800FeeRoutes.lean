import OppermannP2.HalfTerminalQuadraticRebate800FeeRoom
import OppermannP2.HalfTerminalQuadraticRebate800Routes
import OppermannP2.HalfTerminalQuadraticRebate800Initial

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData

open Rebate800Budget (rowLo rowHi trimAt)
open Rebate800Schedule (count recordedStage State headSlot headSlot_in headSlot_recorded_score)
open LegendreP2.Elementary (up)
open private le_up_mul from LegendreP2.Elementary
open private wide unit wide_count unit_count trim_live from OppermannP2.HalfTerminalQuadraticRebate800FeeBounds

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

/-- One saved physical state serves both halves and all finite rows that can read it. -/
def ValidStates (saved : ℕ → TerminalWords) : Prop :=
  ∀ (n : ℕ) (i : Fin 544), InFiniteScore (rowLo i) (rowHi i) n →
    ∀ A, A=n^2 ∨ A=n*(n+1) → ∀ slot ≤ count,
      State n A (rowLo i) slot (saved (recordedStage slot))

theorem replay_valid : ValidStates Rebate800Initial.replay := by
  intro n i band A side slot within
  obtain ⟨lower,_,upper,_⟩ := Rebate800Budget.row_bounds i
  have large : 2^60≤n := by
    by_contra! small
    have left := (Nat.pow_le_pow_right (by decide : 0<2) lower).trans band.1
    have right := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
    rw [←pow_mul] at right
    have gap : (2:ℕ)^(60*128)<2^29504 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact (not_lt_of_ge (left.trans right)) gap
  exact Rebate800Initial.replay_sound large (by omega) band upper side within

def HeadCaps (saved : ℕ → TerminalWords) : Prop :=
  ∀ (i : Fin 544) k, 1600≤k → k<8193 → k<trimAt i →
    rawOffer (saved (recordedStage (headSlot k))) (feeAddress (rowLo i) k 0) (rowHi i-rowLo i) ≤
      trimAt i*(fees i k+667)

def RowTailCaps (saved : ℕ → TerminalWords) : Prop :=
  ∀ (i : Fin 544) k, 8193≤k → k<trimAt i → ∀ run ∈ Rebate800Routes.runs,
    run.bounds.lower ≤ Rebate800Routes.index i k → Rebate800Routes.index i k < run.bounds.upper →
      rawOffer (saved (recordedStage run.bounds.stage))
        (10435+Rebate800Routes.index i k+run.offset) (rowHi i-rowLo i+run.offset) ≤
          trimAt i*(fees i k+667)

/-- Head stages follow a formula in the score. Tail stages follow the common absolute-address runs. -/
def CheckedCaps (saved : ℕ → TerminalWords) : Prop := HeadCaps saved ∧ RowTailCaps saved

/-- The raw comparison is done once for each address and span, before any row division. -/
def AbsoluteTailCaps (saved : ℕ → TerminalWords) : Prop :=
  ∀ run ∈ Rebate800Routes.runs, ∀ j, run.bounds.lower≤j → j<run.bounds.upper →
    (131≤j → j<22706 →
      rawOffer (saved (recordedStage run.bounds.stage)) (10435+j+run.offset) (4+run.offset) ≤
        Wide.raw (j-131)) ∧
    (j<22703 →
      rawOffer (saved (recordedStage run.bounds.stage)) (10435+j+run.offset) (1+run.offset) ≤
        Unit.raw j)

private theorem initial_address : ∀ i : Fin 544, 10435≤feeAddress (rowLo i) 8193 0 := by decide +kernel

private theorem initial_index : ∀ i : Fin 544,
    (if h : i.val<416 then Rebate800Routes.index i 8193=131+4*(wide i h).val
     else Rebate800Routes.index i 8193=(unit i h).val) := by decide +kernel

private theorem index_add (i : Fin 544) {k : ℕ} (late : 8193≤k) :
    Rebate800Routes.index i k=Rebate800Routes.index i 8193+(k-8193) := by
  have shift : feeAddress (rowLo i) k 0=feeAddress (rowLo i) 8193 0+(k-8193) := by
    unfold feeAddress
    omega
  unfold Rebate800Routes.index
  rw [shift,Nat.add_comm (feeAddress (rowLo i) 8193 0),
    Nat.add_sub_assoc (initial_address i),Nat.add_comm (k-8193)]

theorem rowTailCaps_of_absolute {saved : ℕ → TerminalWords}
    (tail : AbsoluteTailCaps saved) : RowTailCaps saved := by
  intro i k late inside run used lower upper
  let j := Rebate800Routes.index i k
  have rawSmall :
      rawOffer (saved (recordedStage run.bounds.stage)) (10435+j+run.offset)
        (rowHi i-rowLo i+run.offset) ≤ tailRaw i (k-8193) := by
    have rawBound := tail run used j lower upper
    have atStart := initial_index i
    have move := index_add i late
    by_cases h : i.val<416
    · rw [dite_eq_left h] at atStart
      have addr : j=131+4*(wide i h).val+(k-8193) := move.trans (congrArg (·+(k-8193)) atStart)
      have size : j<22706 := by
        have fits := Nat.sub_lt_sub_right late inside
        rw [wide_count i h] at fits
        omega
      have word : j-131=4*(wide i h).val+(k-8193) := by omega
      have span : rowHi i-rowLo i=4 := by simp [rowHi,h]
      rw [span,tailRaw,dite_eq_left h,←word]
      exact rawBound.1 (by omega) size
    · rw [dite_eq_right h] at atStart
      have addr : j=(unit i h).val+(k-8193) := move.trans (congrArg (·+(k-8193)) atStart)
      have size : j<22703 := by
        have fits := Nat.sub_lt_sub_right late inside
        rw [unit_count i h] at fits
        omega
      have span : rowHi i-rowLo i=1 := by simp [rowHi,h]
      rw [span,tailRaw,dite_eq_right h,←addr]
      exact rawBound.2 size
  have positive : 0<trimAt i := (by decide : 0<8193).trans_le (trim_live i)
  have rounded := le_up_mul (tailRaw i (k-8193)) (trimAt i) positive
  have cap : tailRaw i (k-8193) ≤ trimAt i*(fees i k+667) := by
    rw [fees,ite_eq_right (not_lt_of_ge late),Nat.mul_comm (trimAt i)]
    exact rounded.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  exact rawSmall.trans (by exact_mod_cast cap)

theorem checkedCaps_of_absolute_tail {saved : ℕ → TerminalWords}
    (head : HeadCaps saved) (tail : AbsoluteTailCaps saved) : CheckedCaps saved :=
  ⟨head, rowTailCaps_of_absolute tail⟩

theorem guardedTailRead {saved : ℕ → TerminalWords} {n A k : ℕ} {i : Fin 544}
    (states : ValidStates saved) (caps : RowTailCaps saved)
    (band : InFiniteScore (rowLo i) (rowHi i) n) (side : A=n^2 ∨ A=n*(n+1))
    (late : 8193≤k) (inside : k<trimAt i) :
    ∃ slot offset words, slot ≤ count ∧ Rebate800Schedule.level (recordedStage slot) ≤ k ∧
      offset ≤ 512 ∧ State n A (rowLo i) slot words ∧
      rawOffer words (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤ trimAt i*(fees i k+667) := by
  obtain ⟨run,used,low,high,slot,score,offset⟩ := Rebate800Routes.locate late inside
  refine ⟨run.bounds.stage,run.offset,saved (recordedStage run.bounds.stage),slot,score,offset,
    states n i band A side run.bounds.stage slot,?_⟩
  rw [←(Rebate800Routes.geometry (offset:=run.offset) late inside).2]
  exact caps i k late inside run used low high

theorem guardedReads_of_states_and_caps {saved : ℕ → TerminalWords}
    (states : ValidStates saved) (caps : CheckedCaps saved) (n : ℕ) : GuardedReads n := by
  intro i band A side k first inside
  by_cases early : k<8193
  · refine ⟨headSlot k,0,saved (recordedStage (headSlot k)),headSlot_in k,headSlot_recorded_score k,
      by decide,states n i band A side (headSlot k) (headSlot_in k),?_⟩
    simpa only [Nat.add_zero] using caps.1 i k first early inside
  · exact guardedTailRead states caps.2 band side (not_lt.mp early) inside

#print axioms guardedReads_of_states_and_caps
#print axioms checkedCaps_of_absolute_tail
#print axioms replay_valid

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData
