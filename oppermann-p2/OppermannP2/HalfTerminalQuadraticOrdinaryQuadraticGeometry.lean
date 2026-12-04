import OppermannP2.HalfTerminalQuadraticRebatedPackedRuns
import OppermannP2.HalfTerminalQuadraticPackedGeometry
import OppermannP2.HalfTerminalQuadraticPackedSpans

/-! For the late quadratic rule, check pair availability and both residual
gaps at the right end, and the first-residual regime at the left end. -/

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryQuadraticGeometry

open LegendreP2.FiniteSieve
open PackedSpans (Span Inside)
open RebatedPackedRuns (Context)

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 0

def amount (ctx : Context) (m s : ℕ) : ℕ :=
  (Rebate.residual ctx.trim s m).toNat

def weight (ctx : Context) : ℕ := ctx.group.score-2*ctx.trim

def firstTarget (ctx : Context) (m s : ℕ) : ℕ :=
  firstResidual 2 (amount ctx m s) (weight ctx)

def secondTarget (ctx : Context) (m s : ℕ) : ℕ :=
  secondResidual 2 (amount ctx m s) (firstTarget ctx m s) ctx.hitCap

def geometryAt (ctx : Context) (m s : ℕ) : Prop :=
  2 ≤ stageDegree ctx.group s ∧ s+2*ctx.group.score ≤ terminalHigh ∧
  ctx.level ≤ s+ctx.group.score ∧ 2*weight ctx < amount ctx m s ∧ amount ctx m s < 3*weight ctx ∧
  Rebate.residual ctx.trim (s+ctx.group.score) 3 < firstTarget ctx m s ∧
  Rebate.residual ctx.trim (s+2*ctx.group.score) 3 < secondTarget ctx m s

instance geometryDecidable (ctx : Context) (m s : ℕ) : Decidable (geometryAt ctx m s) := by
  unfold geometryAt
  infer_instance

private theorem residual_shift {trim s stop shift m : ℕ} (order : s ≤ stop) :
    Rebate.residual trim (s+shift) m = Rebate.residual trim (stop+shift) m + ((stop-s:ℕ):ℤ) := by
  unfold Rebate.residual
  omega

private theorem first_formula {a b : ℕ} (plateau : a < 3*b) :
    firstResidual 2 a b=(a-b)*3/2 := by
  unfold firstResidual
  exact min_eq_right (by omega)

private theorem geometry_shift {ctx : Context} {m s lo hi : ℕ} (lower : lo ≤ s) (upper : s ≤ hi)
    (weights : 3 ≤ ctx.hitCap) (ready : ctx.level ≤ lo+ctx.group.score)
    (left : amount ctx m lo < 3*weight ctx) (right : geometryAt ctx m hi) :
    geometryAt ctx m s := by
  obtain ⟨degree,room,_,positive,plateau,firstBound,secondBound⟩ := right
  let d := hi-s
  have rd : Rebate.residual ctx.trim s m=Rebate.residual ctx.trim hi m+(d:ℤ) := by
    simpa only [Nat.add_zero] using residual_shift (trim:=ctx.trim) (m:=m) (shift:=0) upper
  have hi_pos : 0 ≤ Rebate.residual ctx.trim hi m := by unfold amount at positive; omega
  have rise : amount ctx m s=amount ctx m hi+d := by
    unfold amount
    rw [rd]
    omega
  have left_order : amount ctx m s ≤ amount ctx m lo := by
    have rr := residual_shift (trim:=ctx.trim) (m:=m) (shift:=0) lower
    simp only [Nat.add_zero] at rr
    unfold amount
    omega
  have piece : amount ctx m s < 3*weight ctx := left_order.trans_lt left
  have required : 2*weight ctx < amount ctx m s := by omega
  have gain : firstTarget ctx m hi+d ≤ firstTarget ctx m s := by
    unfold firstTarget
    rw [first_formula plateau,first_formula piece]
    omega
  have noLoss : amount ctx m hi ≤ 2*firstTarget ctx m hi := by
    unfold firstTarget
    rw [first_formula plateau]
    omega
  have secondGain : secondTarget ctx m hi+d ≤ secondTarget ctx m s := by
    unfold secondTarget firstTarget at *
    rw [quadratic_second_two positive (by omega),quadratic_second_two required (by omega)]
    simp only [ite_eq_right (show ctx.hitCap≠2 by omega)]
    omega
  have capacity : (terminalHigh-hi)/ctx.group.score ≤ (terminalHigh-s)/ctx.group.score :=
    Nat.div_le_div_right (Nat.sub_le_sub_left upper terminalHigh)
  refine ⟨degree.trans (min_le_min le_rfl (min_le_min le_rfl capacity)),by omega,by omega,required,piece,?_,?_⟩
  · rw [residual_shift upper]
    have across : (firstTarget ctx m hi:ℤ)+(d:ℤ) ≤ firstTarget ctx m s := by exact_mod_cast gain
    linarith only [firstBound,across]
  · rw [residual_shift upper]
    have across : (secondTarget ctx m hi:ℤ)+(d:ℤ) ≤ secondTarget ctx m s := by exact_mod_cast secondGain
    linarith only [secondBound,across]

private def spanCheck (ctx : Context) (m : ℕ) (span : Span) : Bool :=
  decide (ctx.level ≤ span.1+ctx.group.score ∧ amount ctx m span.1 < 3*weight ctx) &&
    decide (geometryAt ctx m (span.2-1))

def checkGeometry (ctx : Context) (m : ℕ) (spans : List Span) : Bool :=
  decide (ctx.initial=false ∧ 0 < ctx.level ∧ 3 ≤ ctx.hitCap) &&
    spans.all (spanCheck ctx m)

theorem geometry_checked {ctx : Context} {m s : ℕ} {spans : List Span}
    (passed : checkGeometry ctx m spans=true) (inside : Inside s spans) :
    (ctx.initial=false ∧ 0 < ctx.level ∧ 3 ≤ ctx.hitCap) ∧ geometryAt ctx m s := by
  obtain ⟨common,spots⟩ := Bool.and_eq_true_iff.mp passed
  obtain ⟨span,member,lower,upper⟩ := inside
  have conditions : ctx.initial=false ∧ 0 < ctx.level ∧ 3 ≤ ctx.hitCap := of_decide_eq_true common
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp spots span member)
  have beginChecks : ctx.level ≤ span.1+ctx.group.score ∧ amount ctx m span.1 < 3*weight ctx :=
    of_decide_eq_true first
  exact ⟨conditions,geometry_shift lower (Nat.le_sub_one_of_lt upper) conditions.2.2 beginChecks.1
    beginChecks.2 (of_decide_eq_true last)⟩

#print axioms geometry_checked

end OppermannP2.HalfTerminalQuadratic.OrdinaryQuadraticGeometry
