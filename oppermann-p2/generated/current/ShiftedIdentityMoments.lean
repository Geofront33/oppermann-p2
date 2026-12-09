import ShiftedIdentityTensor
import OccupiedWindowDensity
import FeeWeightedInverse
import OppermannP2.Analytic.HeadTail.HeadTailWindowJensenAudit
import Batteries.Tactic.OpenPrivate

/-! The two dominant identity prices are governed by different box
geometry. The diagonal uses dyadic area clipping and Jensen. The
positive power uses the actual two-prime short-axis density. -/
namespace OppermannP2.ShiftedIdentityMoments

open Finset Real TentTailCount ShiftedIdentityTensor
open HeadTailLowScalar (diagonalWidth diagonalRoot)
open HeadTailWindowMoment (shortCap windowMoment)
open PrefixCrossedMomentsAudit (dyad G)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.FullScore (Cell)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSievePrefixPointwiseMomentsExperiment (diagonal_moment positive_moment)
open PrefixCrossedConstantsAudit (geometric_half geometric_three_halves)
open EulerScoreLaw (law)
open TailHeight (height2 height2_log)
open HeadTailDiagonal (clip)
open private dyad_pos dyad_add dyad_inv dyad_rpow cast_axis G_pos
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private fourth2048 from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def diagonalMoment (r : ℝ) (k : Cell) : ℝ :=
  dyad ((1/2:ℝ)*k.1)*clip (3/2) (11/5) r k*sqrt (8+log 2*k.2)

def positiveMoment (rho : ℝ) (k : Cell) : ℝ := rho*dyad ((1/2:ℝ)*k.1+k.2)

def diagonalFactor (lam h : ℝ) : ℝ := (6.27/8)*lam^(-1/2:ℝ)*dyad (-h/4)

def positiveFactor (lam h : ℝ) : ℝ := 24.6*sqrt 2*lam^(-5/4:ℝ)*dyad (-3*h/8)

private theorem reciprocal_ray {h r p lam : ℝ} (lam0 : 0 < lam)
    (rad : lam*dyad (h/2) ≤ r) (pp : 0 ≤ p) :
    (r^p)⁻¹ ≤ lam^(-p)*dyad (-p*h/2) := by
  have base0 : 0 < lam*dyad (h/2) := mul_pos lam0 (dyad_pos _)
  have cap := inv_anti₀ (rpow_pos_of_pos base0 p) (rpow_le_rpow base0.le rad pp)
  rw [mul_rpow lam0.le (dyad_pos (h/2)).le,mul_inv_rev,dyad_rpow,dyad_inv,
    ←rpow_neg lam0.le,mul_comm] at cap
  rw [show -(h/2*p) = -p*h/2 by ring] at cap
  exact cap

theorem diagonal_le (k : Cell) {h r lam : ℝ} (lam0 : 0 < lam)
    (rad : lam*dyad (h/2) ≤ r) :
    diagonalPrice (2^k.1) (2^k.2) r ≤ diagonalFactor lam h*diagonalMoment r k := by
  have rp := (mul_pos lam0 (dyad_pos (h/2))).trans_le rad
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let Q := (M:ℝ)*N/r
  have read := diagonal_moment (M:=M) (N:=N)
    (by dsimp [M]; positivity) (by dsimp [N]; positivity)
    (eta:=0.5) (by norm_num) (y:=r) rp
  have logN : log (N:ℝ) = (k.2:ℝ)*log 2 := by
    unfold N
    push_cast
    rw [log_pow]
  have clipEq : min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) = clip (3/2) (11/5) r k := by
    unfold Q M N clip
    rw [cast_axis,cast_axis,dyad_add]
    congr 2
    ring
  have mom0 : 0 ≤ diagonalMoment r k := by
    have long0 := (dyad_pos ((1/2:ℝ)*k.1)).le
    have area0 := (dyad_pos ((k.1:ℝ)+k.2)).le
    unfold diagonalMoment clip
    positivity
  have root : sqrt (dyad (k.1:ℝ)) = dyad ((1/2:ℝ)*k.1) := by
    rw [sqrt_eq_rpow,dyad_rpow,mul_comm]
  have scale := reciprocal_ray lam0 rad (p:=1/2) (by norm_num)
  change (6.27/4)*ScoreSieveFrequencyBoxExperiment.diagonal M N (1/(4*M))*Q^(1/2:ℝ)*_ ≤ _
  rw [show (1:ℝ)/(4*M)=0.5^2/M by ring,clipEq]
  calc
    _ = (6.27/8)*diagonalMoment r k*(r^(1/2:ℝ))⁻¹ := by
      rw [mul_assoc (6.27/4:ℝ) _ (Q^(1/2:ℝ)),read,logN]
      rw [show 2*(4+(k.2:ℝ)*log 2/2)=8+log 2*k.2 by ring]
      rw [show (M:ℝ)=dyad k.1 from cast_axis k.1,sqrt_div (dyad_pos _).le,root,sqrt_eq_rpow r]
      unfold diagonalMoment
      ring
    _ ≤ (6.27/8)*diagonalMoment r k*(lam^(-(1/2):ℝ)*dyad (-(1/2:ℝ)*h/2)) :=
      mul_le_mul_of_nonneg_left scale (by positivity)
    _ = _ := by unfold diagonalFactor; rw [show -(1/2:ℝ)*h/2 = -h/4 by ring]; ring

private theorem determinant_constant : sqrt (32*sqrt (2:ℝ)) = (2048:ℝ)^(1/4:ℝ) := by
  have p : sqrt (2048:ℝ) = 32*sqrt 2 := by
    rw [show (2048:ℝ)=32^2*2 by norm_num,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤32)]
  rw [←p,sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (by norm_num : (0:ℝ)≤2048)]
  norm_num

private theorem determinant_scaled : (2048:ℝ)^(1/4:ℝ)*dyad (-1/4) = 4*sqrt 2 := by
  rw [fourth2048]
  change dyad (11/4)*dyad (-1/4) = 4*sqrt 2
  rw [←dyad_add,show (11/4:ℝ)+(-1/4) = 2+1/2 by norm_num,dyad_add]
  unfold dyad
  rw [←sqrt_eq_rpow,show (2:ℝ)^(2:ℝ)=4 by norm_num]

theorem positive_le (k : Cell) {h r lam rho : ℝ}
    (lam0 : 0 < lam) (rho0 : 0 ≤ rho) (rad : lam*dyad (h/2) ≤ r) :
    positivePrice (2^k.1) (2^k.2) (dyad h) r rho ≤ positiveFactor lam h*positiveMoment rho k := by
  have rp := (mul_pos lam0 (dyad_pos (h/2))).trans_le rad
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  have read := positive_moment (M:=M) (N:=N)
    (by dsimp [M]; positivity) (by dsimp [N]; positivity)
    (X:=dyad h/2) (div_pos (dyad_pos _) (by norm_num)) (eta:=0.5) (by norm_num) (y:=r) (rho:=rho) rp
  have axis : (M:ℝ)^(1/2:ℝ)*(N:ℝ) = dyad ((1/2:ℝ)*k.1+k.2) := by
    unfold M N
    rw [cast_axis,cast_axis,dyad_rpow,←dyad_add]
    congr 1
    ring
  have ref : (dyad h/2)^(1/4:ℝ) = dyad (h/4)*dyad (-1/4) := by
    rw [div_rpow (dyad_pos _).le (by norm_num),dyad_rpow,div_eq_mul_inv,
      show (2:ℝ)^(1/4:ℝ)=dyad (1/4) from rfl,dyad_inv]
    congr 2 <;> ring
  have scale := reciprocal_ray lam0 rad (p:=5/4) (by norm_num)
  have coef : sqrt (2:ℝ) = (2048:ℝ)^(1/4:ℝ)*dyad (-1/4)/4 := by
    linarith only [determinant_scaled]
  change (24.6/2)*ScoreSieveFrequencyBoxExperiment.positive M N (dyad h/2) (1/(4*M)) rho*
    ((M:ℝ)*N/r)^(5/4:ℝ) ≤ _
  rw [show (1:ℝ)/(4*M)=0.5^2/M by ring,mul_assoc (24.6/2:ℝ),read,
    determinant_constant,ref]
  calc
    _ = (24.6*sqrt 2*dyad (h/4)*positiveMoment rho k)*(r^(5/4:ℝ))⁻¹ := by
      unfold positiveMoment
      rw [←axis,coef]
      ring
    _ ≤ (24.6*sqrt 2*dyad (h/4)*positiveMoment rho k)*
      (lam^(-(5/4):ℝ)*dyad (-(5/4:ℝ)*h/2)) :=
      mul_le_mul_of_nonneg_left scale (by
        have nh := (dyad_pos (h/4)).le
        have nk := (dyad_pos ((1/2:ℝ)*k.1+k.2)).le
        unfold positiveMoment
        positivity)
    _ = _ := by
      unfold positiveFactor
      rw [show -(5/4:ℝ)*h/2 = -5*h/8 by ring,show (-(5/4):ℝ) = -5/4 by norm_num]
      rw [show -3*h/8 = h/4+(-5*h/8) by ring,dyad_add]
      ring

private theorem diag_width {h : ℝ} (h0 : 0 ≤ h) :
    HeadTailDiagonal.plateau (11/5) (0.4949:ℝ) h (0.55*h)+1+PrefixCrossedMomentsAudit.G (3/2) ≤ diagonalWidth h := by
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have le : log ((11/5:ℝ)/(0.4949:ℝ)) ≤ log 8 := log_le_log (by norm_num) (by norm_num)
  have eq : log (8:ℝ) = 3*log 2 := by
    rw [show (8:ℝ)=2^(3:ℕ) by norm_num,log_pow]
    norm_num
  have logBound : log ((11/5:ℝ)/(0.4949:ℝ))/log 2 ≤ 3 := (div_le_iff₀ lp).mpr (le.trans_eq eq)
  have g : PrefixCrossedMomentsAudit.G (3/2) ≤ 1.54693 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_three_halves
  have cap : HeadTailDiagonal.plateau (11/5) (0.4949:ℝ) h (0.55*h) ≤ 0.05*h+3.4 := by
    unfold HeadTailDiagonal.plateau
    apply max_le
    · positivity
    · linarith only [logBound]
  unfold diagonalWidth
  linarith only [cap,g]

theorem diagonal_sum (T : Finset Cell) {h r : ℝ} (h0 : 0 ≤ h)
    (rad : (0.4949:ℝ)*dyad (h/2) ≤ r) (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (long : ∀ k ∈ T, (k.1:ℝ) ≤ 0.4459*h) :
    (∑ k ∈ T,diagonalMoment r k) ≤
      diagonalWidth h*dyad (0.4459*h/2)*3.41422*diagonalRoot h := by
  have core := HeadTailDiagonal.sum_diagonal_jensen T (t:=3/2) (c:=11/5) (lam:=(0.4949:ℝ))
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
  have core0 : 0 ≤ HeadTailDiagonal.plateau (11/5) (0.4949:ℝ) h (0.55*h)+1+PrefixCrossedMomentsAudit.G (3/2) := by
    have p : 0 ≤ HeadTailDiagonal.plateau (11/5) (0.4949:ℝ) h (0.55*h) := le_max_left _ _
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

def diagonalBudget (h : ℝ) : ℝ :=
  diagonalWidth h*3.41422*diagonalRoot h*(6.27/8)*(0.4949:ℝ)^(-1/2:ℝ)*dyad (-0.02705*h)

def positiveBudget (h : ℝ) : ℝ :=
  3.41422*windowMoment (1/2) 0.1041 0.0132 h 0.0005*24.6*sqrt 2*
    (0.4949:ℝ)^(-5/4:ℝ)*dyad (-0.021925*h)

theorem positive_sum (theta : Theta4) {n s : ℕ} {terminal : ℕ → ℤ} (height : 112 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n),∃ w > 0,(terminal p,w) ∈ law p)
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxes n s terminal) (rho : Cell → ℝ)
    (rho0 : ∀ k ∈ T, 0 ≤ rho k)
    (density : ∀ k ∈ T,rho k ≤ ((OccupiedSupport.shortAxis n s terminal k.2).card:ℝ)/dyad k.2) :
    (∑ k∈T,positiveMoment (rho k) k) ≤
      dyad (0.353075*height2 n)*3.41422*windowMoment (1/2) 0.1041 0.0132 (height2 n) 0.0005 := by
  let h := height2 n
  have p := OccupiedWindowDensity.actual_rectangle_moment theta height choices T covered
    (a:=1/2) (t:=1/2) (sigma:=0.0132) (by norm_num) (by norm_num) (by norm_num) density
  have geom : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
    simpa only [PrefixCrossedMomentsAudit.G,dyad,neg_div] using geometric_half
  have expTotal : (1/2:ℝ)*(0.55*h)+(1/2:ℝ)*shortCap 0.1041 h=0.353075*h := by
    unfold shortCap
    ring
  rw [OccupiedSupport.gap_eq,show ScoreSieveDyadicBudget.gross=(0.55:ℝ) by norm_num [ScoreSieveDyadicBudget.gross],
    show EulerScoreLaw.delta=(0.0005:ℝ) by norm_num [EulerScoreLaw.delta],expTotal,
    show (1/2+1/2:ℝ)=1 by norm_num] at p
  simp only [one_mul] at p
  have left0 : (0:ℝ) ≤ ∑ k∈T,positiveMoment (rho k) k :=
    sum_nonneg (fun k hk => mul_nonneg (rho0 k hk) (dyad_pos _).le)
  have mo0 : 0 ≤ windowMoment (1/2) 0.1041 0.0132 h 0.0005 :=
    nonneg_of_mul_nonneg_right (left0.trans p) (mul_pos (dyad_pos _) (G_pos (by norm_num)))
  exact p.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left geom (dyad_pos _).le) mo0)

/-- Sum the physical diagonal and positive prices from the actual
selected boxes. The distinct-prime density is used only for the positive price. -/
theorem sum_diagonal_positive {n s : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (theta : Theta4)
    (xp : 0 < reference n) (height : 112 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n),∃ w > 0,(terminal p,w) ∈ law p)
    (T : Finset Cell) (covered : T ⊆ OccupiedSupport.boxes n s terminal) (rho : Cell → ℝ)
    (rho0 : ∀ k ∈ T, 0 ≤ rho k)
    (density : ∀ k ∈ T,rho k ≤ ((OccupiedSupport.shortAxis n s terminal k.2).card:ℝ)/dyad k.2)
    (radius : (0.4949:ℝ)*dyad (height2 n/2) ≤ r) :
    let h := height2 n
    ((∑ k∈T,diagonalPrice (2^k.1) (2^k.2) r) ≤ diagonalBudget h) ∧
    ((∑ k∈T,positivePrice (2^k.1) (2^k.2) (reference n) r (rho k)) ≤ positiveBudget h) := by
  intro h
  have hp : 0 ≤ height2 n := by
    unfold height2
    exact div_nonneg (by linarith only [height]) (log_nonneg (by norm_num))
  have X : reference n = dyad h := by
    unfold dyad
    rw [rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  have geo (k : Cell) (hk : k ∈ T) :=
    OccupiedBoxGeometry.box_bounds (le_trans (by norm_num) height) choices (covered hk)
  have d := diagonal_sum T hp radius (fun k hk => (geo k hk).2.2) (fun k hk => (geo k hk).1)
  have p := positive_sum theta height choices T covered rho rho0 density
  set_option maxHeartbeats 400000 in
  constructor
  · calc
      _ ≤ ∑ k∈T,diagonalFactor 0.4949 h*diagonalMoment r k :=
        sum_le_sum (fun k _ => diagonal_le k (by norm_num) radius)
      _ ≤ diagonalFactor 0.4949 h*(diagonalWidth h*dyad (0.4459*h/2)*3.41422*diagonalRoot h) := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left d
        exact mul_nonneg (by positivity) (dyad_pos _).le
      _ = _ := by
        unfold diagonalFactor diagonalBudget
        rw [show -0.02705*h=-h/4+(0.4459*h/2) by ring,dyad_add]
        ring
  · rw [X]
    calc
      _ ≤ ∑ k∈T,positiveFactor 0.4949 h*positiveMoment (rho k) k :=
        sum_le_sum (fun k hk => positive_le k (by norm_num) (rho0 k hk) radius)
      _ ≤ positiveFactor 0.4949 h*(dyad (0.353075*h)*3.41422*windowMoment (1/2) 0.1041 0.0132 h 0.0005) := by
        rw [←mul_sum]
        apply mul_le_mul_of_nonneg_left p
        exact mul_nonneg (by positivity) (dyad_pos _).le
      _ = _ := by
        unfold positiveFactor positiveBudget
        rw [show -0.021925*h=-3*h/8+0.353075*h by ring,dyad_add]
        ring

#print axioms diagonal_le
#print axioms positive_le
#print axioms diagonal_sum
#print axioms sum_diagonal_positive

end
end OppermannP2.ShiftedIdentityMoments
