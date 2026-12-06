import OppermannP2.Analytic.HeadTail.HeadTailBudgetPartsAudit
import OppermannP2.Analytic.HeadTail.HeadTailExceptionalProjectionAudit

/-! The same three dyadic moments pay the singleton sieve packets.
Their two off-diagonal sums use the narrower prime short-axis cap. -/

namespace OppermannP2.HeadTailSingletonBudget

open Finset Real
open TentTailCount (cutoff reference logReference)
open HeadTailIdentityPrice HeadTailIdentityMoment
open HeadTailLowFootprint (height2 boxes box_bounds)
open HeadTailExceptional (headShortCoordinates head_opposite_moments)
open HeadTailLowScalar (diagonalMultiplier positiveMultiplier inverseMultiplier diagonalRoot diagonalWidth foldedWidth)
open PrefixCrossedMomentsAudit (dyad)
open PrefixCrossedConstantsAudit (geometric_half geometric_quarter geometric_five_quarters)
open LegendreP2.FullScore (Cell)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open private lambda headFee from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private height2_log from OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit
open private dyad_pos dyad_add G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

/-- Singleton identity-body budget, before the common one-seam fee. -/
def identityBody (h : ℝ) : ℝ := diagonalBudget h +
  3.41422^2*positiveMultiplier h*dyad (-0.038*h) +
  1.72548*6.2853*inverseMultiplier h*dyad (-0.0315*h)

/-- The folded singleton body uses the same three pre-fold moments,
with a convergent divisor weight for each. -/
def foldedBody (h : ℝ) : ℝ :=
  ((3.464102*0.032)*(3.41422*(diagonalMultiplier h*diagonalRoot h)*foldedWidth h))*dyad (-0.02705*h) +
  (10.392306*0.032*3.41422^2)*positiveMultiplier h*dyad (-0.038*h) +
  (41.03246*0.000026*1.72548*6.2853)*inverseMultiplier h*dyad (-0.0315*h)

theorem singleton_eq (h J : ℝ) : HeadTailBudgetParts.singleton h J =
    1.162075*(2*J+1)*identityBody h + 1.162075*foldedBody h := by
  unfold HeadTailBudgetParts.singleton identityBody foldedBody headFee
  ring

private theorem half_le : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
  simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_half

private theorem quarter_le : PrefixCrossedMomentsAudit.G (1/4) ≤ 6.2853 := by
  simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_quarter

private theorem five_quarters_le : PrefixCrossedMomentsAudit.G (5/4) ≤ 1.72548 := by
  simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_five_quarters

/-- Occupied singleton boxes have short logarithmic size at most
`.124 h` and area at most `.55 h`. Both off-diagonal moments follow
from the same opposite-boundary geometric sum. -/
theorem opposite_sums {n : ℕ} {terminal : ℕ → ℤ} (T : Finset Cell)
    (large : 3 ≤ cutoff n) (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (occupied : ∀ k∈T, k∈boxes n 0 terminal ∧ (headShortCoordinates n terminal k).Nonempty) :
    let h := height2 n
    ((∑ k∈T, positiveMoment 1 k) ≤ 3.41422^2*dyad (0.337*h)) ∧
    ((∑ k∈T, inverseMoment 1 k) ≤ 1.72548*6.2853*dyad (0.7185*h)) := by
  intro h
  have p := head_opposite_moments T large xp height choices occupied (rho:=fun _ => 1)
    (fun _ _ => le_rfl) (a:=1/2) (t:=1/2) (by norm_num) (by norm_num)
  have u := head_opposite_moments T large xp height choices occupied (rho:=fun _ => 1)
    (fun _ _ => le_rfl) (a:=5/4) (t:=1/4) (by norm_num) (by norm_num)
  have pExp : (1/2:ℝ)*0.55+(1/2)*0.124 = 0.337 := by norm_num
  have uExp : (5/4:ℝ)*0.55+(1/4)*0.124 = 0.7185 := by norm_num
  have pHead : (1/2+1/2:ℝ)=1 := by norm_num
  have uHead : (5/4+1/4:ℝ)=1.5 := by norm_num
  rw [pExp,pHead] at p
  rw [uExp,uHead] at u
  have p' : (∑ k∈T,positiveMoment 1 k) ≤
      dyad (0.337*h)*PrefixCrossedMomentsAudit.G (1/2)*PrefixCrossedMomentsAudit.G (1/2) := by
    simpa only [positiveMoment,one_mul] using p
  have u' : (∑ k∈T,inverseMoment 1 k) ≤
      dyad (0.7185*h)*PrefixCrossedMomentsAudit.G (5/4)*PrefixCrossedMomentsAudit.G (1/4) := by
    simpa only [inverseMoment,one_mul] using u
  constructor
  · apply p'.trans
    have hp := mul_le_mul half_le half_le (G_pos (by norm_num : (0:ℝ)<1/2)).le (by norm_num)
    have hq := mul_le_mul_of_nonneg_right hp (dyad_pos (0.337*h)).le
    convert hq using 1 <;> ring
  · apply u'.trans
    have hp := mul_le_mul five_quarters_le quarter_le (G_pos (by norm_num : (0:ℝ)<1/4)).le (by norm_num)
    have hq := mul_le_mul_of_nonneg_right hp (dyad_pos (0.7185*h)).le
    convert hq using 1 <;> ring

/-- Price all active identity rectangles for the singleton contribution.
No pair-density estimate is needed for their off-diagonal terms. -/
theorem sum_identity_prices {n A B : ℕ} {terminal : ℕ → ℤ} (T : Finset Cell)
    (large : 3 ≤ cutoff n) (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (occupied : ∀ k∈T, k∈boxes n 0 terminal ∧ (headShortCoordinates n terminal k).Nonempty)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ k∈T,boxPrice n A B k 1) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*identityBody (height2 n) := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  have scale : logReference n = h*log 2 := (height2_log n).symm
  have lp : 0 < logReference n := by linarith only [height]
  have h0 : 0 ≤ h := div_nonneg lp.le (log_nonneg (by norm_num))
  have budget0 : 0 ≤ r/logReference n := div_nonneg (by positivity) lp.le
  have cap (k : Cell) (hk : k∈T) := box_bounds xp height choices (occupied k hk).1
  have d := diagonal_sum T h0 radius
    (fun k hk => by simpa only [show ScoreSieveDyadicBudget.gross=(0.55:ℝ) by norm_num [ScoreSieveDyadicBudget.gross]]
      using (cap k hk).2.2) (fun k hk => (cap k hk).1)
  obtain ⟨p,u⟩ := opposite_sums T large xp height choices occupied
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have D0 : 0 ≤ diagonalMultiplier h*dyad (-h/4) :=
    mul_nonneg (by unfold diagonalMultiplier; positivity) (dyad_pos _).le
  have P0 : 0 ≤ positiveMultiplier h*dyad (-3*h/8) :=
    mul_nonneg (by unfold positiveMultiplier; positivity) (dyad_pos _).le
  have U0 : 0 ≤ inverseMultiplier h*dyad (-3*h/4) :=
    mul_nonneg (by unfold inverseMultiplier; positivity) (dyad_pos _).le
  calc
    _ ≤ ∑ k∈T,(r/logReference n)*(diagonalMultiplier h*dyad (-h/4)*diagonalMoment r k+
        positiveMultiplier h*dyad (-3*h/8)*positiveMoment 1 k+
        inverseMultiplier h*dyad (-3*h/4)*inverseMoment 1 k) :=
      sum_le_sum (fun k _ => box_price_le k xp height scale zero_le_one radius)
    _ ≤ (r/logReference n)*((diagonalMultiplier h*dyad (-h/4))*(diagonalWidth h*dyad (0.4459*h/2)*3.41422*diagonalRoot h) +
        (positiveMultiplier h*dyad (-3*h/8))*(3.41422^2*dyad (0.337*h)) +
        (inverseMultiplier h*dyad (-3*h/4))*(1.72548*6.2853*dyad (0.7185*h))) := by
      rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left d D0) (mul_le_mul_of_nonneg_left p P0))
        (mul_le_mul_of_nonneg_left u U0)) budget0
    _ = _ := by
      unfold identityBody diagonalBudget
      rw [show -0.02705*h = -h/4+0.4459*h/2 by ring,
        show -0.038*h = -3*h/8+0.337*h by ring,
        show -0.0315*h = -3*h/4+0.7185*h by ring,dyad_add,dyad_add,dyad_add]
      ring

#print axioms singleton_eq
#print axioms opposite_sums
#print axioms sum_identity_prices

end
end OppermannP2.HeadTailSingletonBudget
