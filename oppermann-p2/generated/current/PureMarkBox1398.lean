import ImprovedFrequencyTent
import OppermannP2.Analytic.HeadTail.MonotoneHighMarkRayAudit
import Batteries.Tactic.OpenPrivate

/-! Homogeneous pure-mark rectangles with the improved equal-frequency price. -/
namespace OppermannP2.PureMarkBox1398

open Real Finset
open LegendreP2.DyadicPrimeMass (Theta4)
open MonotoneHighMarkBoxAudit (scoreBox highPrimeEta)
open MonotoneHighMarkScoreAudit (exists_rank_cutoffs mark_weight_at_4455)
open ScoreSievePhysical (markedPrimes mem_markedPrimes markWeight)
open ScoreSieveLevels (marked)
open ScoreSieveFrequencyBoxExperiment (diagonal inverse positive)
open ImprovedFrequencyBlockPowers (halfPrice threeQuartersPrice inverseBase)
open PrefixPurePrice (pure_diagonal_physical)
open ScoreSievePrefixPointwiseMomentsExperiment (inverse_moment positive_moment)
open private sqrt_le_scaled from OppermannP2.Analytic.HeadTail.PrefixPurePriceAudit

noncomputable section

theorem homogeneous {M N : ℕ} {X E Q : ℝ} (np : 0 < N) (qp : 0 < Q) :
    min (ImprovedFrequencyTent.uniformPrice M N X E 1 Q)
        (ImprovedFrequencyTent.smallPrice M N X E 1 Q) ≤
      (10.05/2)*(diagonal M N E*Q) + 62*(inverse M N X E 1*Q) +
        34*(positive M N X E 1*Q^(5/4:ℝ)) := by
  let D := diagonal M N E
  let I := inverse M N X E 1
  let P := positive M N X E 1
  have d0 : 0 ≤ D := by unfold D diagonal; positivity
  have i0 : 0 ≤ I := by unfold I inverse; positivity
  have p0 : 0 ≤ P := by unfold P positive; positivity
  have ieq : inverseBase M N X E 1 = I := by
    unfold I inverseBase inverse DeterminantCorrelation.inverseCost
    congr 2
    ring
  have half_le : halfPrice M N X E 1 ≤ D/2+1.5*I := by
    have sr : sqrt (2:ℝ) ≤ 1.5 := (sqrt_le_iff).2 (by norm_num)
    unfold halfPrice
    rw [ieq]
    exact add_le_add (le_refl (D/2)) (mul_le_mul_of_nonneg_right sr i0)
  have hp0 : 0 ≤ halfPrice M N X E 1 := by unfold halfPrice; rw [ieq]; positivity
  have tq_le : threeQuartersPrice M N X E 1 ≤ 2*I := by
    unfold threeQuartersPrice
    rw [ieq]
    exact div_le_self (by positivity) (one_le_rpow (by exact_mod_cast np) (by norm_num))
  have tq0 : 0 ≤ threeQuartersPrice M N X E 1 := by
    unfold threeQuartersPrice
    rw [ieq]
    positivity
  by_cases hi : (1/2:ℝ) ≤ Q
  · refine (min_le_left _ _).trans ?_
    have half := sqrt_le_scaled hi
    have three : Q^(3/4:ℝ) ≤ 1.5*Q := by
      by_cases h : Q ≤ 1
      · exact (rpow_le_rpow_of_exponent_ge qp h (by norm_num : (1/2:ℝ) ≤ 3/4)).trans half
      · have v : Q^(3/4:ℝ) ≤ Q^(1:ℝ) :=
          rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num : (3/4:ℝ) ≤ 1)
        rw [rpow_one] at v
        exact v.trans (by linarith only [qp])
    have a := mul_le_mul half_le half (rpow_nonneg qp.le _) (by positivity)
    have b := mul_le_mul tq_le three (rpow_nonneg qp.le _) (by positivity)
    unfold ImprovedFrequencyTent.uniformPrice
    change _ + _ + 24.6*P*Q^(5/4:ℝ) ≤ _
    nlinarith only [a,b,mul_nonneg d0 qp.le,mul_nonneg i0 qp.le,
      mul_nonneg p0 (rpow_nonneg qp.le (5/4:ℝ))]
  · refine (min_le_right _ _).trans ?_
    have lo : Q ≤ 1/2 := le_of_not_ge hi
    have qq : Q^2 ≤ Q/2 := by nlinarith only [mul_nonneg qp.le (sub_nonneg.mpr lo)]
    have qpos : Q^2 ≤ Q^(5/4:ℝ) := by
      rw [←rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge qp (by linarith only [lo]) (by norm_num)
    have a := mul_le_mul half_le qq (sq_nonneg Q) (by positivity)
    have b := mul_le_mul tq_le qq (sq_nonneg Q) (by positivity)
    have c := mul_le_mul_of_nonneg_left qpos p0
    unfold ImprovedFrequencyTent.smallPrice
    change Q^2*(_+_+34*P) ≤ _
    nlinarith only [a,b,c,mul_nonneg i0 qp.le]

def pureDiagonal (M N : ℕ) (r : ℝ) : ℝ :=
  10.05*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/r

def pureNonzero (M N : ℕ) (X r : ℝ) : ℝ :=
  26*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(r*X^(1/4:ℝ)) +
  34*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/r^(5/4:ℝ)

theorem physical {M N : ℕ} (mp : 0 < M) (np : 0 < N)
    {X eta r : ℝ} (xp : 0 < X) (eta0 : 0 ≤ eta) (rp : 0 < r) :
    let Q := (M:ℝ)*N/r
    min (ImprovedFrequencyTent.uniformPrice M N X (eta^2/M) 1 Q)
        (ImprovedFrequencyTent.smallPrice M N X (eta^2/M) 1 Q) ≤
      eta*(pureDiagonal M N r/2+3*pureNonzero M N X r) := by
  intro Q
  have qp : 0 < Q := by dsimp [Q]; positivity
  have b := homogeneous (M:=M) (X:=X) (E:=eta^2/M) np qp
  dsimp [Q] at b
  rw [pure_diagonal_physical mp np eta0 rp,inverse_moment mp np xp eta0 rp,
    positive_moment mp np xp eta0 rp] at b
  simp only [mul_one] at b
  refine b.trans ?_
  unfold pureDiagonal pureNonzero
  have v : 0 ≤ eta*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(r*X^(1/4:ℝ)) :=
    by positivity
  have p : 0 ≤ eta*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/r^(5/4:ℝ) :=
    by positivity
  calc
    _ ≤ (10.05/2)*(eta*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/r) +
        78*(eta*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(r*X^(1/4:ℝ))) +
        102*(eta*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/r^(5/4:ℝ)) :=
          by linarith only [v,p]
    _ = _ := by ring

#print axioms homogeneous
#print axioms physical

end
end OppermannP2.PureMarkBox1398
