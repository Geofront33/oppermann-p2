import SharedZeroAudit
import SharedZeroRough
import ExtendedPackedSeed
import Fixed800HeadWords
import Payment800Join

/-! Join the single folded replay and the shared integer fee budget.
The rough lower bound uses only two digits of the old ordinary prefix. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open LegendreP2 FiniteSieve SimdWords
open HalfTerminalFive (TentCountAt)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open HalfTerminalQuadratic
open OppermannP2.CoupledLattice.Packed.Extended
open private next_level from OppermannP2.HalfTerminalSharedRestart

set_option exponentiation.threshold 5000
set_option maxRecDepth 5000

private def billAt (c : ℕ) : ChordBill :=
  if c=0 then fixedBill0 else if c=1 then fixedBill1 else if c=2 then fixedBill2 else fixedBill3

def headTape (c : ℕ) : HeadTape :=
  ⟨(billAt c).first,(billAt c).first+(billAt c).steps,headWord c 0,headWord c 1⟩

def allHeadTapes : List HeadTape := [headTape 0,headTape 1,headTape 2,headTape 3]

def quoteAudit800 : Audit := paymentAudit 4200 allHeadTapes tailWord

private theorem bill_at_row (i : ℕ) : billAt (chordAt i)=fixedRowBill i := by
  unfold chordAt fixedRowBill
  split_ifs <;> simp [billAt]

private theorem tape_in (i : ℕ) : headTape (chordAt i) ∈ allHeadTapes := by
  unfold chordAt
  split_ifs <;> simp [allHeadTapes]

private theorem tape_scope (i : ℕ) :
    (headTape (chordAt i)).last ≤ maxRow ∧ (headTape (chordAt i)).last-(headTape (chordAt i)).first < 256 := by
  unfold chordAt
  split_ifs <;> decide

private theorem lastScore : stageScore 4200=headSplit := by decide +kernel

private theorem ranks {i : ℕ} (before : i < 4200) : 2*(Rebased.group i).score ≤ terminalHigh := by
  have value : stageScore (i+1)=(Rebased.group i).score := next_level 128 i
  have order : stageScore (i+1) ≤ headSplit := (stageScore_mono (Nat.succ_le_of_lt before)).trans_eq lastScore
  rw [value] at order
  exact (Nat.mul_le_mul_left 2 order).trans (by decide)

theorem countOfAuditedReplay {n tailBound : ℕ} {old : FiniteSieve.Packed.Pair} {seed result : State}
    (start : 2^524 ≤ n^2+2*n) (finish : n^2+2*n < 2^800) (mass : MassEdgeBound)
    (initialChecked : seedState reference lastLattice 0 (Rebased.liftPacked 17664 old)=some seed)
    (oldSound : ∀ {A lower : ℕ}, lower ≤ reference →
      (2:ℕ)^lower ≤ (HalfJoint.width n)^128 →
      Rebased.OrdinarySound Grid.Q n A reference lower Rebased.base
        (Simd.wordTable Simd.words (Rebased.liftPacked 17664 old)))
    (oldZero : baseAmount ≤ digit old.b 0) (oldOne : baseAmount ≤ digit old.b 1)
    (tailFit : tailWord < 2^(128*35678)) (tailBound_small : tailBound ≤ 4000000000000000)
    (tailMax : ∀ j < tailSupport, tailAt tailWord j ≤ tailBound)
    (headLeft : ∀ i ≤ maxRow, endpointCost800 (headAt (chordAt i) 0) ≤ (fixedRowBill i).headFirst)
    (headRight : ∀ i ≤ maxRow, endpointCost800 (headAt (chordAt i) 1) ≤ (fixedRowBill i).headLast)
    (variation : ∀ i ≤ maxRow, allTailVariation tailSupport tailFallUpper tailRiseUpper (tailAt tailWord)+
      headEdge headSplit tailFallUpper tailRiseUpper tailBound (headAt (chordAt i) 0)
        (headAt (chordAt i) 1) ≤ (fixedRowBill i).variation)
    (checked : auditedRun quoteAudit800 reference lastLattice 0 0 seed 4200=some result) :
    TentCountAt fixedCountDivisor n := by
  have large : 511 ≤ n := by
    by_contra! small
    have power := Nat.pow_le_pow_left (show n≤510 by omega) 2
    have bound : n^2+2*n ≤ 510^2+2*510 := by omega
    exact (by decide : ¬(2:ℕ)^524 ≤ 510^2+2*510) (start.trans bound)
  let initial := Simd.wordTable Simd.words (Rebased.liftPacked 17664 old)
  have init : Rebased.Refines reference (CoupledSingleton.Frame.seed initial (Rebased.center reference 0))
      (seed.frame lastLattice) :=
    seedState_refines (by decide) (by decide) (by decide) initialChecked
  have replay := verifiedReplay_of_run (by decide) (by decide) (by decide) init
    (fun _ h => ranks h) (auditedRun_sound checked).1
  have ⟨headOffers,tailOffers⟩ := offers_of_audit lastScore checked
  have rowSound {A i : ℕ} (live : i ≤ maxRow) (band : InFiniteScore (rowLo i) (rowHeight i) n) :
      Rebased.OrdinarySound Grid.Q n A reference (rowLo i-1) Rebased.base initial := by
    apply oldSound ((Nat.sub_le ..).trans (head_room live).1)
    exact_mod_cast half_length_score large (by unfold rowLo; omega) band.1
  apply countFromFixedStagePayments start finish (tailAt_packed tailFit).symm
    (tailCarryFreeOfMax800 (fun j live => (tailMax j live).trans tailBound_small)) tailMax headLeft headRight variation
  · intro i live band A _
    exact rough_of_seed_words oldZero oldOne (rowSound (A:=A) live band)
  · intro i live band A p side prime cut primeLive
    have limits := fixedRowBill_live live
    have tapeLimits := tape_scope i
    have head := headOffers _ (tape_in i) tapeLimits.1 tapeLimits.2
    have read := paid_physical_quote live
      (a:=(fixedRowBill i).first) (b:=(fixedRowBill i).first+(fixedRowBill i).steps)
      limits.1 limits.2.1 (by have positive := limits.2.2; omega)
      mass (fun _ saved => replay.sound (Nat.zero_le _) mass (fun c => rowSound (A:=A) live band c) saved)
      (by simpa only [headTape,bill_at_row] using head) tailOffers prime cut primeLive
    exact read

#print axioms countOfAuditedReplay

end OppermannP2.FiniteFeeChord.Zero800.Fixed
