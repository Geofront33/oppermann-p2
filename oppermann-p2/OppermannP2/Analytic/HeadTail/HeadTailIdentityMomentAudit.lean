import OppermannP2.Analytic.HeadTail.HeadTailIdentityPriceAudit
import OppermannP2.Analytic.HeadTail.HeadTailWindowJensenAudit

/-! The occupied low-mark boxes pay one identity term per height. -/

namespace OppermannP2.HeadTailIdentityMoment

open Finset Real TentTailCount HeadTailIdentityPrice
open HeadTailLowScalar (diagonalWidth diagonalRoot diagonalMultiplier positiveMultiplier inverseMultiplier)
open HeadTailWindowMoment (shortCap windowMoment)
open PrefixCrossedMomentsAudit (dyad)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open ScoreSievePhysicalAxes (ordinarySet)
open PrefixCrossedConstantsAudit (geometric_half geometric_five_quarters geometric_three_halves)
open private dyad_pos dyad_add G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private lambda from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private height2_log from OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit

noncomputable section

def diagonalBudget (h : ℝ) : ℝ := 3.41422*(diagonalMultiplier h*diagonalRoot h)*diagonalWidth h*dyad (-0.02705*h)

def positiveBudget (h : ℝ) : ℝ :=
  3.41422*(positiveMultiplier h*windowMoment (1/2) 0.1041 0.0132 h 0.0005)*dyad (-0.021925*h)

def inverseBudget (h : ℝ) : ℝ :=
  1.72548*(inverseMultiplier h*windowMoment (1/4) 0.1041 0.016 h 0.0005)*dyad (-0.0234625*h)

private theorem diag_width {h : ℝ} (h0 : 0 ≤ h) :
    HeadTailDiagonal.plateau (11/5) lambda h (0.55*h)+1+PrefixCrossedMomentsAudit.G (3/2) ≤ diagonalWidth h := by
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have le : log ((11/5:ℝ)/lambda) ≤ log 8 := log_le_log (by norm_num [lambda]) (by norm_num [lambda])
  have eq : log (8:ℝ) = 3*log 2 := by
    rw [show (8:ℝ)=2^(3:ℕ) by norm_num,log_pow]
    norm_num
  have logBound : log ((11/5:ℝ)/lambda)/log 2 ≤ 3 := (div_le_iff₀ lp).mpr (le.trans_eq eq)
  have g : PrefixCrossedMomentsAudit.G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_three_halves
  have cap : HeadTailDiagonal.plateau (11/5) lambda h (0.55*h) ≤ 0.05*h+3.4 := by
    unfold HeadTailDiagonal.plateau
    apply max_le
    · positivity
    · linarith only [logBound]
  unfold diagonalWidth
  linarith only [cap,g]

theorem diagonal_sum (T : Finset Cell) {h r : ℝ} (h0 : 0 ≤ h)
    (rad : lambda*dyad (h/2) ≤ r) (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (long : ∀ k ∈ T, (k.1:ℝ) ≤ 0.4459*h) :
    (∑ k ∈ T,diagonalMoment r k) ≤
      diagonalWidth h*dyad (0.4459*h/2)*3.41422*diagonalRoot h := by
  have core := HeadTailDiagonal.sum_diagonal_jensen T (t:=3/2) (c:=11/5) (lam:=lambda)
    (area:=0.55*h) (long:=0.4459*h) (C:=8) (l:=log 2)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by linarith only [h0]) (by linarith only [h0]) (by norm_num) (log_nonneg (by norm_num)) rad area long
  have g : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_half
  have root : sqrt (8+log 2*((0.55*h+h/2+1)/2-0.4459*h+PrefixCrossedMomentsAudit.G (1/2))) ≤ diagonalRoot h := by
    unfold diagonalRoot
    apply sqrt_le_sqrt
    have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
    have step := mul_le_mul_of_nonneg_left
      (show (0.55*h+h/2+1)/2-0.4459*h+PrefixCrossedMomentsAudit.G (1/2) ≤ 0.0791*h+0.5+3.41422 by
        linarith only [g]) log0
    rw [mul_comm (log (2:ℝ)) (0.0791*h+0.5+3.41422)] at step
    exact add_le_add le_rfl step
  have core0 : 0 ≤ HeadTailDiagonal.plateau (11/5) lambda h (0.55*h)+1+PrefixCrossedMomentsAudit.G (3/2) := by
    have p : 0 ≤ HeadTailDiagonal.plateau (11/5) lambda h (0.55*h) := le_max_left _ _
    have q := (G_pos (show (0:ℝ)<3/2 by norm_num)).le
    linarith only [p,q]
  have width0 : 0 ≤ diagonalWidth h := core0.trans (diag_width h0)
  have middle : 0 ≤ diagonalWidth h*dyad (0.4459*h/2)*3.41422 := by
    exact mul_nonneg (mul_nonneg width0 (dyad_pos _).le) (by norm_num)
  unfold diagonalMoment
  apply core.trans
  apply mul_le_mul _ root (sqrt_nonneg _) middle
  apply mul_le_mul _ g (G_pos (by norm_num)).le (mul_nonneg width0 (dyad_pos _).le)
  exact mul_le_mul_of_nonneg_right (diag_width h0) (dyad_pos _).le

theorem sum_prices {n A B : ℕ} {terminal : ℕ → ℤ} (theta : Theta4)
    (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈EulerScoreLaw.law p)
    (T : Finset Cell) (covered : T ⊆ HeadTailLowFootprint.boxes n 0 terminal)
    (rho : Cell → ℝ) (rho0 : ∀ k ∈ T, 0 ≤ rho k)
    (density : ∀ k ∈ T,rho k ≤ ((HeadTailLowFootprint.shortAxis n 0 terminal k.2).card:ℝ)/dyad k.2)
    (radius : lambda*dyad (HeadTailLowFootprint.height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    let h := HeadTailLowFootprint.height2 n
    let r : ℝ := halfRadius (B-A)
    (∑ k ∈ T,boxPrice n A B k (rho k)) ≤
      (r/logReference n)*(diagonalBudget h+positiveBudget h+inverseBudget h) := by
  intro h r
  have scale : logReference n = h*log 2 := (height2_log n).symm
  have lp : 0 < logReference n := by linarith only [height]
  have h0 : 0 ≤ h := div_nonneg lp.le (log_nonneg (by norm_num))
  have budget0 : 0 ≤ r/logReference n := div_nonneg (by positivity) lp.le
  have cap (k : Cell) (hk : k∈T) := HeadTailLowFootprint.box_bounds xp height choices (covered hk)
  have grossEq : ScoreSieveDyadicBudget.gross = (0.55:ℝ) := by norm_num [ScoreSieveDyadicBudget.gross]
  have deltaEq : EulerScoreLaw.delta = (0.0005:ℝ) := by norm_num [EulerScoreLaw.delta]
  have d := diagonal_sum T h0 radius (fun k hk => by simpa only [grossEq] using (cap k hk).2.2)
    (fun k hk => (cap k hk).1)
  have p := HeadTailLowFootprint.actual_rectangle_moment theta xp height choices T covered
    (a:=1/2) (t:=1/2) (sigma:=0.0132) (by norm_num) (by norm_num) (by norm_num) density
  have u := HeadTailLowFootprint.actual_rectangle_moment theta xp height choices T covered
    (a:=5/4) (t:=1/4) (sigma:=0.016) (by norm_num) (by norm_num) (by norm_num) density
  have gP : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_half
  have gU : PrefixCrossedMomentsAudit.G (5/4) ≤ 1.72548 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_five_quarters
  have p3 : (1/2:ℝ)*(0.55*h)+(1/2:ℝ)*shortCap 0.1041 h=0.353075*h := by unfold shortCap; ring
  have u3 : (5/4:ℝ)*(0.55*h)+(1/4:ℝ)*shortCap 0.1041 h=0.7265375*h := by unfold shortCap; ring
  have pSum : (∑ k∈T,positiveMoment (rho k) k) ≤
      dyad (0.353075*h)*3.41422*windowMoment (1/2) 0.1041 0.0132 h 0.0005 := by
    rw [HeadTailLowFootprint.gap_eq,grossEq,deltaEq,p3,
      show (1/2+1/2:ℝ)=1 by norm_num] at p
    simp only [one_mul] at p
    apply p.trans
    have p0 : 0 ≤ windowMoment (1/2) 0.1041 0.0132 h 0.0005 := by
      have nonneg : 0 ≤ ∑ k∈T,rho k*dyad ((1/2:ℝ)*k.1+k.2) :=
        sum_nonneg (fun k hk => mul_nonneg (rho0 k hk) (dyad_pos _).le)
      exact nonneg_of_mul_nonneg_right (nonneg.trans p) (mul_pos (dyad_pos _) (G_pos (by norm_num)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gP (dyad_pos _).le) p0
  have uSum : (∑ k∈T,inverseMoment (rho k) k) ≤
      dyad (0.7265375*h)*1.72548*windowMoment (1/4) 0.1041 0.016 h 0.0005 := by
    rw [HeadTailLowFootprint.gap_eq, grossEq, deltaEq,
      show (5/4+1/4:ℝ)=1.5 by norm_num,u3] at u
    apply u.trans
    have u0 : 0 ≤ windowMoment (1/4) 0.1041 0.016 h 0.0005 := by
      have nonneg : 0 ≤ ∑ k∈T,rho k*dyad ((5/4:ℝ)*k.1+1.5*k.2) :=
        sum_nonneg (fun k hk => mul_nonneg (rho0 k hk) (dyad_pos _).le)
      exact nonneg_of_mul_nonneg_right (nonneg.trans u) (mul_pos (dyad_pos _) (G_pos (by norm_num)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gU (dyad_pos _).le) u0
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have D0 : 0 ≤ diagonalMultiplier h*dyad (-h/4) := by
    unfold diagonalMultiplier
    exact mul_nonneg (by positivity) (dyad_pos _).le
  have P0 : 0 ≤ positiveMultiplier h*dyad (-3*h/8) := by
    unfold positiveMultiplier
    exact mul_nonneg (by positivity) (dyad_pos _).le
  have U0 : 0 ≤ inverseMultiplier h*dyad (-3*h/4) := by
    unfold inverseMultiplier
    exact mul_nonneg (by positivity) (dyad_pos _).le
  calc
    _ ≤ ∑ k∈T,(r/logReference n)*(diagonalMultiplier h*dyad (-h/4)*diagonalMoment r k+
        positiveMultiplier h*dyad (-3*h/8)*positiveMoment (rho k) k+
        inverseMultiplier h*dyad (-3*h/4)*inverseMoment (rho k) k) :=
      sum_le_sum (fun k hk => box_price_le k xp height scale (rho0 k hk) radius)
    _ ≤ (r/logReference n)*((diagonalMultiplier h*dyad (-h/4))*(diagonalWidth h*dyad (0.4459*h/2)*3.41422*diagonalRoot h) +
        (positiveMultiplier h*dyad (-3*h/8))*(dyad (0.353075*h)*3.41422*windowMoment (1/2) 0.1041 0.0132 h 0.0005) +
        (inverseMultiplier h*dyad (-3*h/4))*(dyad (0.7265375*h)*1.72548*windowMoment (1/4) 0.1041 0.016 h 0.0005)) := by
      rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left d D0) (mul_le_mul_of_nonneg_left pSum P0))
        (mul_le_mul_of_nonneg_left uSum U0)) budget0
    _ = _ := by
      unfold diagonalBudget positiveBudget inverseBudget
      rw [show -0.02705*h = -h/4+0.4459*h/2 by ring,
        show -0.021925*h = -3*h/8+0.353075*h by ring,
        show -0.0234625*h = -3*h/4+0.7265375*h by ring,dyad_add,dyad_add,dyad_add]
      ring

#print axioms sum_prices

end
end OppermannP2.HeadTailIdentityMoment
