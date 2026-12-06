import OppermannP2.Analytic.HeadTail.HeadTailKernelEnergyAudit
import OppermannP2.Analytic.HeadTail.HeadTailClippedPriceAudit
import OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
import OppermannP2.Analytic.HeadTail.HeadTailColumnNormAudit
import OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit

/-! The identity Möbius term pays three uniform dyadic moments. -/

namespace OppermannP2.HeadTailIdentityPrice

open Finset Real TentTailCount HeadTailBoxKernel
open HeadTailLowScalar (diagonalMultiplier positiveMultiplier inverseMultiplier positive_multiplier_eq inverse_multiplier_eq)
open PrefixCrossedMomentsAudit (dyad G)
open HeadTailDiagonal (clip plateau)
open LegendreP2.FullScore (Cell)
open ScoreSieveFrequencyBoxExperiment (positive inverse)
open ScoreSievePrefixPointwiseMomentsExperiment (positive_moment inverse_moment)
open ScoreSievePrefixFourierKernelExperiment (uniformPrice smallPrice)
open private dyad_pos dyad_add dyad_inv dyad_rpow cast_axis G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private lambda from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def diagonalMoment (r : ℝ) (k : Cell) : ℝ :=
  dyad ((1/2:ℝ)*k.1)*clip (3/2) (11/5) r k*sqrt (8+log 2*k.2)

def positiveMoment (rho : ℝ) (k : Cell) : ℝ := rho*dyad ((1/2:ℝ)*k.1+k.2)

def inverseMoment (rho : ℝ) (k : Cell) : ℝ := rho*dyad ((5/4:ℝ)*k.1+1.5*k.2)

def boxPrice (n A B : ℕ) (k : Cell) (rho : ℝ) : ℝ :=
  quotientPrice n A B 1 (2^k.1) (2^k.2) (1/(4*((2^k.1:ℕ):ℝ))) rho

private theorem radius_reciprocal {h r p : ℝ} (rp : lambda*dyad (h/2) ≤ r) (pp : 0 ≤ p) :
    (r^p)⁻¹ ≤ lambda^(-p)*dyad (-p*h/2) := by
  have base0 : 0 < lambda*dyad (h/2) := mul_pos (by norm_num) (dyad_pos _)
  have hpow := inv_anti₀ (rpow_pos_of_pos base0 p) (rpow_le_rpow base0.le rp pp)
  rw [mul_rpow (by norm_num) (dyad_pos (h/2)).le, mul_inv_rev,
    dyad_rpow, dyad_inv, ←rpow_neg (by norm_num : 0 ≤ lambda), mul_comm] at hpow
  rw [show -(h/2*p) = -p*h/2 by ring] at hpow
  exact hpow

private theorem determinant_constants : sqrt (32*sqrt (2:ℝ)) = (2048:ℝ)^(1/4:ℝ) ∧
    sqrt (16*sqrt (8:ℝ)) = (2048:ℝ)^(1/4:ℝ) := by
  have twice : sqrt (sqrt (2048:ℝ)) = (2048:ℝ)^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (by norm_num : (0:ℝ)≤2048)]
    norm_num
  have p : sqrt (2048:ℝ) = 32*sqrt 2 := by
    rw [show (2048:ℝ)=32^2*2 by norm_num, sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤32)]
  have u : sqrt (2048:ℝ) = 16*sqrt 8 := by
    rw [show (2048:ℝ)=16^2*8 by norm_num,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ)≤16)]
  exact ⟨by rwa [p] at twice, by rwa [u] at twice⟩

private theorem reference_dyad {n : ℕ} (xp : 0 < reference n) {h : ℝ}
    (scale : logReference n = h*log 2) : reference n = dyad h := by
  unfold dyad
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm,←scale]
  exact (exp_log xp).symm

private theorem half_reference {n : ℕ} (xp : 0 < reference n) {h : ℝ}
    (scale : logReference n = h*log 2) :
    (reference n/2)^(1/4:ℝ) = dyad (h/4)*dyad (-1/4) := by
  rw [reference_dyad xp scale, div_rpow (dyad_pos _).le (by norm_num),
    dyad_rpow,div_eq_mul_inv,show (2:ℝ)^(1/4:ℝ)=dyad (1/4) from rfl,dyad_inv]
  congr 2 <;> ring

private theorem pow_axes (k : Cell) (a b : ℝ) :
    (((2^k.1:ℕ):ℝ)^a)*(((2^k.2:ℕ):ℝ)^b) = dyad (a*k.1+b*k.2) := by
  rw [cast_axis,cast_axis,dyad_rpow,dyad_rpow,←dyad_add]
  congr 1
  ring

/-- The pointwise identity price in units of physical radius divided by
the logarithmic height. Its three weights can be summed independently. -/
theorem box_price_le {n A B : ℕ} {h rho : ℝ} (k : Cell) (xp : 0 < reference n)
    (height : 1000 ≤ logReference n) (scale : logReference n = h*log 2) (rho0 : 0 ≤ rho)
    (radius : lambda*dyad (h/2) ≤ (halfRadius (B-A):ℝ)) :
    let r : ℝ := halfRadius (B-A)
    boxPrice n A B k rho ≤ (r/logReference n)*(
      diagonalMultiplier h*dyad (-h/4)*diagonalMoment r k +
      positiveMultiplier h*dyad (-3*h/8)*positiveMoment rho k +
      inverseMultiplier h*dyad (-3*h/4)*inverseMoment rho k) := by
  intro r
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  have mp : 0 < M := by dsimp [M]; positivity
  have np : 0 < N := by dsimp [N]; positivity
  have rp : 0 < r := (mul_pos (by norm_num) (dyad_pos (h/2))).trans_le radius
  have lp : 0 < logReference n := by linarith only [height]
  have xp' : 0 < reference n/2 := by positivity
  have box_eq : boxPrice n A B k rho = (r/2)*min
      (uniformPrice M N (reference n/2) ((0.5:ℝ)^2/M) rho ((M:ℝ)*N/r))
      (smallPrice M N (reference n/2) ((0.5:ℝ)^2/M) rho ((M:ℝ)*N/r)) := by
    unfold boxPrice quotientPrice
    simp only [one_pow,mul_one,Nat.cast_ofNat,ScoreSieveCoprime.quotientBase,Nat.cast_one,div_one,Nat.ceil_natCast]
    change r/2 * min (uniformPrice M N (reference n/2) _ rho _) (smallPrice M N (reference n/2) _ rho _) = _
    rw [show 2*(r/2)=r by ring,show (1:ℝ)/(4*M)=0.5^2/M by ring]
  have raw := HeadTailDiagonal.dyadic_kernel_mixed_price_exact (X:=reference n/2)
    (eta:=0.5) k (by norm_num) rho0 rp
  dsimp only at raw
  let Q := (M:ℝ)*N/r
  have p := positive_moment (rho:=rho) mp np xp' (by norm_num : (0:ℝ)≤0.5) rp
  have u := inverse_moment (rho:=rho) mp np xp' (by norm_num : (0:ℝ)≤0.5) rp
  rw [determinant_constants.1,half_reference xp scale] at p
  rw [determinant_constants.2,half_reference xp scale] at u
  have pAxes : (M:ℝ)^(1/2:ℝ)*(N:ℝ)=dyad ((1/2:ℝ)*k.1+k.2) := by
    simpa only [rpow_one,one_mul] using pow_axes k (1/2) 1
  have uAxes : (M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)=dyad ((5/4:ℝ)*k.1+1.5*k.2) := by
    simpa only [show (1.5:ℝ)=3/2 by norm_num] using pow_axes k (5/4) 1.5
  have dp : (r/2)*(6.27*0.5*sqrt (8+(k.2:ℝ)*log 2)*sqrt (dyad (k.1:ℝ)/r)*clip (3/2) (11/5) r k) ≤
      (r/logReference n)*(diagonalMultiplier h*dyad (-h/4)*diagonalMoment r k) := by
    have coefficient := radius_reciprocal radius (p:=1/2) (by norm_num)
    have root : sqrt (dyad (k.1:ℝ)) = dyad ((1/2:ℝ)*k.1) := by
      rw [sqrt_eq_rpow,dyad_rpow,mul_comm]
    have moment0 : 0 ≤ diagonalMoment r k := by
      have long0 := (dyad_pos ((1/2:ℝ)*k.1)).le
      have area0 := (dyad_pos ((k.1:ℝ)+k.2)).le
      unfold diagonalMoment clip
      positivity
    calc
      _ = (r*(6.27/4)*diagonalMoment r k) * (r^(1/2:ℝ))⁻¹ := by
        rw [sqrt_div (dyad_pos _).le,root,sqrt_eq_rpow r,mul_comm (k.2:ℝ)]
        unfold diagonalMoment
        ring
      _ ≤ (r*(6.27/4)*diagonalMoment r k)*(lambda^(-(1/2):ℝ)*dyad (-(1/2:ℝ)*h/2)) :=
        mul_le_mul_of_nonneg_left coefficient (by positivity)
      _ = _ := by
        rw [show -(1/2:ℝ)*h/2 = -h/4 by ring]
        unfold diagonalMultiplier
        rw [← scale]
        field_simp [lp.ne']
        ring
  have pp : (r/2)*(24.6*positive M N (reference n/2) (0.5^2/M) rho*Q^(5/4:ℝ)) ≤
      (r/logReference n)*(positiveMultiplier h*dyad (-3*h/8)*positiveMoment rho k) := by
    have coefficient := radius_reciprocal radius (p:=5/4) (by norm_num)
    have hx := (dyad_pos (h/4)).le
    have he := (dyad_pos (-1/4)).le
    have hk := (dyad_pos ((1/2:ℝ)*k.1+k.2)).le
    calc
      _ = (r*(24.6/4)*(2048:ℝ)^(1/4:ℝ)*dyad (h/4)*dyad (-1/4)*positiveMoment rho k) *
          (r^(5/4:ℝ))⁻¹ := by
        rw [mul_assoc (24.6:ℝ),show Q = (M:ℝ)*N/r from rfl,p,positiveMoment,←pAxes]
        ring
      _ ≤ (r*(24.6/4)*(2048:ℝ)^(1/4:ℝ)*dyad (h/4)*dyad (-1/4)*positiveMoment rho k)*
          (lambda^(-(5/4):ℝ)*dyad (-(5/4:ℝ)*h/2)) :=
        mul_le_mul_of_nonneg_left coefficient (by unfold positiveMoment; positivity)
      _ = (r/logReference n)*(logReference n/4*24.6*(2048:ℝ)^(1/4:ℝ)*dyad (-1/4)*lambda^(-5/4:ℝ))*
          (dyad (h/4)*dyad (-(5/4:ℝ)*h/2))*positiveMoment rho k := by
        rw [show (-(5/4):ℝ)=-5/4 by norm_num]
        field_simp [lp.ne'] <;> ring
      _ = _ := by
        have mulEq : h*log 2/4*24.6*(2048:ℝ)^(1/4:ℝ)*dyad (-1/4)*lambda^(-5/4:ℝ) =
            positiveMultiplier h := positive_multiplier_eq h
        rw [scale,mulEq,←dyad_add,show h/4+ -(5/4:ℝ)*h/2 = -3*h/8 by ring]
        ring
  have up : (r/2)*(15.2*inverse M N (reference n/2) (0.5^2/M) rho*Q) ≤
      (r/logReference n)*(inverseMultiplier h*dyad (-3*h/4)*inverseMoment rho k) := by
    have coefficient := radius_reciprocal radius (p:=1) (by norm_num)
    have hx := (dyad_pos (-h/4)).le
    have he := (dyad_pos (1/4)).le
    have hk := (dyad_pos ((5/4:ℝ)*k.1+1.5*k.2)).le
    rw [rpow_one,neg_one_mul] at coefficient
    calc
      _ = (r*(15.2/4)*(2048:ℝ)^(1/4:ℝ)*dyad (-h/4)*dyad (1/4)*inverseMoment rho k)*r⁻¹ := by
        rw [mul_assoc (15.2:ℝ),show Q = (M:ℝ)*N/r from rfl,u,inverseMoment,←uAxes]
        simp only [div_eq_mul_inv,mul_inv_rev,dyad_inv]
        rw [show -(h*4⁻¹) = -h*4⁻¹ by ring,show -(-1*4⁻¹:ℝ)=1*4⁻¹ by ring]
        ring
      _ ≤ (r*(15.2/4)*(2048:ℝ)^(1/4:ℝ)*dyad (-h/4)*dyad (1/4)*inverseMoment rho k)*
          (lambda^(-1:ℝ)*dyad (-h/2)) :=
        mul_le_mul_of_nonneg_left coefficient (by unfold inverseMoment; positivity)
      _ = (r/logReference n)*(logReference n/4*15.2*(2048:ℝ)^(1/4:ℝ)*dyad (1/4)/lambda)*
          (dyad (-h/4)*dyad (-h/2))*inverseMoment rho k := by
        rw [rpow_neg_one]
        field_simp [lp.ne',show (lambda:ℝ)≠0 by norm_num] <;> ring
      _ = _ := by
        have mulEq : h*log 2/4*15.2*(2048:ℝ)^(1/4:ℝ)*dyad (1/4)/lambda =
            inverseMultiplier h := inverse_multiplier_eq h
        rw [scale,mulEq,←dyad_add,show -h/4+ -h/2 = -3*h/4 by ring]
        ring
  rw [box_eq]
  calc
    _ ≤ (r/2)*((6.27*0.5*sqrt (8+(k.2:ℝ)*log 2)*sqrt (dyad (k.1:ℝ)/r)*clip (3/2) (11/5) r k)+
        (15.2*inverse M N (reference n/2) (0.5^2/M) rho*Q)+
        (24.6*positive M N (reference n/2) (0.5^2/M) rho*Q^(5/4:ℝ))) :=
      mul_le_mul_of_nonneg_left raw (by positivity : 0 ≤ r/2)
    _ ≤ _ := by
      rw [mul_add,mul_add]
      exact (add_le_add (add_le_add dp up) pp).trans_eq (by ring)

end
end OppermannP2.HeadTailIdentityPrice
