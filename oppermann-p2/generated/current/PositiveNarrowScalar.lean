import PositiveNarrowRay
import OppermannP2.Analytic.ScoreSieveDirectedTranscendentals
import Batteries.Tactic.OpenPrivate

/-! One rational envelope for the crossed positive moment. The input
slots are short-axis losses from a fixed anchor, independent of height. -/

namespace OppermannP2.PositiveNarrowScalar

open Finset Real PositiveNarrowRay
open private integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates

private def ln2Low : ℚ := 0.6931471803
private def ln2High : ℚ := 0.6931471808
private def left (k : ℕ) : ℚ := (0.0528*1230-((k:ℚ)+1))*ln2Low-0.0005
private def nextRatio (k : ℕ) : ℚ := (0.0528*1230+((k:ℚ)+1))*ln2High/left k
private def reduction (k : ℕ) : ℕ :=
  if 4 ≤ nextRatio k then 2 else if 2 ≤ nextRatio k then 1 else 0

private def massWord : Array ℕ := #[
  308313,616457,924895,1233775,1543245,1853456,2164561,2476714,2790074,3104804,
  3421069,3739040,4058894,4380813,4704986,5031610,5360890,5693043,6028295,6366887,
  6709076,7054960,7405055,7759557,8118780,8483056,8852743,9228224,9609910,9998245,
  10393711,10796830,11208172,11628358,12058074,12498075,12949201,13412391,
  13888564,14379043,14885088,15408203]

def massRat (k : ℕ) : ℚ := (massWord[k]! : ℚ)/10000000

private def massEval (k : ℕ) : ℚ :=
  ScoreSieveDirectedTranscendentals.logUpper (nextRatio k) (reduction k) 16 +
    151.3/(2*(left k)^4) + 363.12/(left k)^5 + 1/(2:ℚ)^(63-k)

private def rowValid (k : ℕ) : Bool :=
  decide (0 < left k ∧ 0 ≤ (0.0528:ℚ)*1230-((k:ℚ)+1) ∧
    (2:ℚ)^reduction k ≤ nextRatio k ∧ massEval k ≤ massRat k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range 42).all rowValid = true := by decide +kernel

theorem massRat_nonneg (k : ℕ) : 0 ≤ massRat k := by unfold massRat; positivity

set_option maxHeartbeats 500000 in
theorem mass_cap {k : ℕ} (kmax : k < 42) : anchorMass k ≤ (massRat k:ℝ) := by
  obtain ⟨lpos,coeff,reduce,eval⟩ := of_decide_eq_true
    (List.all_eq_true.mp checked k (List.mem_range.mpr kmax))
  let a := anchorOrdinaryBottom k*(1230*log 2)
  let z := anchorOrdinaryTop k*(1230*log 2)
  have L2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have ae : a = (0.0528*1230-((k:ℝ)+1))*log 2-0.0005 := by
    unfold a anchorOrdinaryBottom EulerScoreLaw.delta
    field_simp [L2.ne']
    ring
  have ze : z = (0.0528*1230+((k:ℝ)+1))*log 2 := by
    unfold z anchorOrdinaryTop
    ring
  have lb : (left k:ℝ) ≤ a := by
    rw [ae]
    unfold left ln2Low
    push_cast
    have c : 0 ≤ (0.0528:ℝ)*1230-((k:ℝ)+1) := by
      have kt : (k:ℝ) < 42 := by exact_mod_cast kmax
      linarith only [kt]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le c) _
  have zb : z ≤ (0.0528*1230+((k:ℝ)+1))*(ln2High:ℝ) := by
    rw [ze]
    exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity)
  have lp : 0 < (left k:ℝ) := by exact_mod_cast lpos
  have ap := lp.trans_le lb
  have zp : 0 < z := by rw [ze]; positivity
  have zeq : z/a = anchorOrdinaryTop k/anchorOrdinaryBottom k := by
    unfold z a
    exact mul_div_mul_right _ _ (show 1230*log (2:ℝ) ≠ 0 by positivity)
  have qr : z/a ≤ (nextRatio k:ℝ) := by
    unfold nextRatio
    push_cast
    exact (div_le_div_of_nonneg_left zp.le lp lb).trans (div_le_div_of_nonneg_right zb lp.le)
  have logCap := ScoreSieveDirectedTranscendentals.log_enclosure_upper (div_pos zp ap)
    (nextRatio k) (reduction k) 16 qr reduce
  have err := ExplicitPrimeEstimates.reciprocalRadius_antitone lp lb
  have d : (((63-k:ℕ):ℝ)*log 2) ≤ a := by
    rw [ae,Nat.cast_sub (by omega : k ≤ 63)]
    have l : (0.69:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [l]
  have ep : exp (-a) ≤ ((1/(2:ℚ)^(63-k):ℚ):ℝ) := by
    apply (exp_le_exp.mpr (neg_le_neg d)).trans
    push_cast
    rw [exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),one_div]
  have rr : ExplicitPrimeEstimates.reciprocalRadius (left k:ℝ) ≤
      (151.3/(2*(left k)^4)+363.12/(left k)^5:ℚ) := by
    unfold ExplicitPrimeEstimates.reciprocalRadius integralRadius
    push_cast
    have p := div_nonneg (by norm_num : (0:ℝ) ≤ 151.3) (show 0 ≤ (left k:ℝ)^4 by positivity)
    have q := div_nonneg (by norm_num : (0:ℝ) ≤ 151.3) (show 0 ≤ (left k:ℝ)^5 by positivity)
    ring_nf at p q ⊢
    linarith only [p,q]
  unfold anchorMass
  change log (anchorOrdinaryTop k/anchorOrdinaryBottom k)+ExplicitPrimeEstimates.reciprocalRadius a+exp (-a) ≤ _
  rw [←zeq]
  refine (add_le_add (add_le_add logCap (err.trans rr)) ep).trans ?_
  simpa [massEval,Rat.cast_add,add_assoc] using (show (massEval k:ℝ) ≤ (massRat k:ℝ) by exact_mod_cast eval)

#print axioms mass_cap

end OppermannP2.PositiveNarrowScalar
