import DeterminantCorrelation
import Mathlib.Analysis.Real.Pi.Bounds

/-! Convert the complete sinc non-equal-frequency quadratic form into
normalized physical prices. The factor one half is the coefficient of
the original triangular sum after dividing by the physical radius. -/

namespace OppermannP2.CompleteSincBoxPrices

open Real
open DeterminantCorrelation (inverseCost)

noncomputable section

def bandwidth (M N : ℕ) (r : ℝ) : ℝ := 8*(M:ℝ)*N/(π*r)

def normalizedPositive (M N : ℕ) (X E rho A₀ A₁ : ℝ) : ℝ :=
  sqrt (E*(64*sqrt (X/((M:ℝ)*N))*rho^2*A₀*A₁))/2

def normalizedInverse (M N : ℕ) (X E rho A₀ : ℝ) : ℝ :=
  sqrt (E*(4*inverseCost M N X*rho*A₀^2/sqrt (N:ℝ)))/2

private theorem bandwidth_le (M N : ℕ) {X r : ℝ} (xp : 0 < X)
    (rad : 0.4949*sqrt X ≤ r) : bandwidth M N r ≤ 5.2*((M:ℝ)*N)/sqrt X := by
  have sp : 0 < sqrt X := sqrt_pos.mpr xp
  have lower := mul_le_mul_of_nonneg_left rad pi_pos.le
  have constant : (8:ℝ)/5.2 ≤ π*0.4949 := by linarith only [pi_gt_d2]
  have scaled := mul_le_mul_of_nonneg_right constant sp.le
  have denom : (8/5.2:ℝ)*sqrt X ≤ π*r := scaled.trans (by simpa only [mul_assoc] using lower)
  unfold bandwidth
  calc
    _ ≤ 8*(M:ℝ)*N/((8/5.2:ℝ)*sqrt X) := div_le_div_of_nonneg_left (by positivity) (by positivity) denom
    _ = _ := by field_simp [sp.ne']

private theorem square_width {Z X : ℝ} (xp : 0 < X) :
    (5.2*Z/sqrt X)^2 = 5.2^2*Z^2/X := by
  rw [div_pow,mul_pow,sq_sqrt xp.le]

private theorem positive_width {Z X : ℝ} (zp : 0 < Z) (xp : 0 < X) :
    sqrt (X/Z)*(5.2*Z/sqrt X)^2*sqrt (5.2*Z/sqrt X) ≤ 62.192*Z^2/X^(3/4:ℝ) := by
  have sp : 0 < sqrt X := sqrt_pos.mpr xp
  have roots : sqrt (X/Z)*sqrt (5.2*Z/sqrt X) = sqrt 5.2*X^(1/4:ℝ) := by
    rw [←sqrt_mul (by positivity : 0 ≤ X/Z)]
    have inside : (X/Z)*(5.2*Z/sqrt X)=5.2*sqrt X := by
      have ratio : X/sqrt X=sqrt X := (div_eq_iff sp.ne').mpr (by rw [←pow_two,sq_sqrt xp.le])
      calc
        _ = 5.2*(X/sqrt X) := by field_simp [zp.ne',sp.ne']
        _ = _ := by rw [ratio]
    rw [inside,sqrt_mul (by norm_num),sqrt_eq_rpow (sqrt X),sqrt_eq_rpow X,←rpow_mul xp.le]
    norm_num
  have power : X^(3/4:ℝ)*X^(1/4:ℝ) = X := by
    rw [←rpow_add xp]
    norm_num
  have coeff : sqrt (5.2:ℝ) ≤ 2.3 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  calc
    _ = (5.2*Z/sqrt X)^2*(sqrt (X/Z)*sqrt (5.2*Z/sqrt X)) := by ring
    _ = (5.2^2*Z^2/X)*(sqrt 5.2*X^(1/4:ℝ)) := by rw [square_width xp,roots]
    _ ≤ (5.2^2*Z^2/X)*(2.3*X^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right coeff (by positivity)) (by positivity)
    _ = 62.192*Z^2*(X^(1/4:ℝ)/X) := by ring
    _ = _ := by
      have ratio : X^(1/4:ℝ)/X=1/X^(3/4:ℝ) := by
        apply (div_eq_div_iff xp.ne' (rpow_pos_of_pos xp _).ne').mpr
        rw [one_mul,mul_comm,power]
      rw [ratio]
      ring

private theorem inverse_width (M N : ℕ) {X : ℝ} (np : 0 < N) (xp : 0 < X) :
    sqrt (8*(M:ℝ)*(N:ℝ)^2/X)/sqrt (N:ℝ) = sqrt 8*sqrt ((M:ℝ)*N)/sqrt X := by
  have nr : (0:ℝ)<N := by exact_mod_cast np
  rw [←sqrt_div (by positivity : 0 ≤ 8*(M:ℝ)*(N:ℝ)^2/X)]
  have inside : (8*(M:ℝ)*(N:ℝ)^2/X)/(N:ℝ)=8*((M:ℝ)*N)/X := by
    field_simp [nr.ne',xp.ne']
  rw [inside,sqrt_div (by positivity),sqrt_mul (by norm_num)]

private theorem positive_price {M N : ℕ} {X r E rho A₀ A₁ : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (E0 : 0 ≤ E) (rho0 : 0 ≤ rho)
    (A₀0 : 0 ≤ A₀) (A₁0 : 0 ≤ A₁) (rad : 0.4949*sqrt X ≤ r)
    (h₀ : A₀ ≤ 4*bandwidth M N r) (h₁ : A₁ ≤ 6*(bandwidth M N r*sqrt (bandwidth M N r))) :
    normalizedPositive M N X E rho A₀ A₁ ≤ 160*sqrt ((M:ℝ)*E)*rho*(M:ℝ)^(1/2:ℝ)*N/X^(3/8:ℝ) := by
  let Z : ℝ := (M:ℝ)*N
  let U := bandwidth M N r
  let W := 5.2*Z/sqrt X
  have zp : 0 < Z := by unfold Z; positivity
  have rp : 0 < r := (by positivity : 0 < 0.4949*sqrt X).trans_le rad
  have U0 : 0 ≤ U := by unfold U bandwidth; positivity
  have W0 : 0 ≤ W := by unfold W; positivity
  have uw : U ≤ W := bandwidth_le M N xp rad
  have moment : A₀*A₁ ≤ (4*U)*(6*(U*sqrt U)) := mul_le_mul h₀ h₁ A₁0 (by positivity)
  have window : U^2*sqrt U ≤ W^2*sqrt W :=
    mul_le_mul (pow_le_pow_left₀ U0 uw 2) (sqrt_le_sqrt uw) (sqrt_nonneg _) (sq_nonneg W)
  have start : (normalizedPositive M N X E rho A₀ A₁)^2 ≤
      384*E*rho^2*(sqrt (X/Z)*W^2*sqrt W) := by
    unfold normalizedPositive
    rw [div_pow,sq_sqrt (by positivity)]
    calc
      _ = (16*E*rho^2*sqrt (X/Z))*(A₀*A₁) := by unfold Z; ring
      _ ≤ (16*E*rho^2*sqrt (X/Z))*((4*U)*(6*(U*sqrt U))) :=
        mul_le_mul_of_nonneg_left moment (by positivity)
      _ = (384*E*rho^2*sqrt (X/Z))*(U^2*sqrt U) := by ring
      _ ≤ (384*E*rho^2*sqrt (X/Z))*(W^2*sqrt W) :=
        mul_le_mul_of_nonneg_left window (by positivity)
      _ = _ := by ring
  have target : (160*sqrt ((M:ℝ)*E)*rho*(M:ℝ)^(1/2:ℝ)*N/X^(3/8:ℝ))^2 =
      25600*E*rho^2*(Z^2/X^(3/4:ℝ)) := by
    have xpow : (X^(3/8:ℝ))^2=X^(3/4:ℝ) := by rw [←rpow_natCast,←rpow_mul xp.le]; norm_num
    have mpow : (((M:ℝ)^(1/2:ℝ))^2)=(M:ℝ) := by rw [←sqrt_eq_rpow,sq_sqrt (Nat.cast_nonneg _)]
    simp only [div_pow,mul_pow,xpow,mpow,sq_sqrt (by positivity : 0 ≤ (M:ℝ)*E)]
    unfold Z
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [target]
  refine start.trans ?_
  calc
    _ ≤ 384*E*rho^2*(62.192*Z^2/X^(3/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (positive_width zp xp) (by positivity)
    _ = (384*62.192)*(E*rho^2*(Z^2/X^(3/4:ℝ))) := by ring
    _ ≤ _ := by
      have b := mul_le_mul_of_nonneg_right (by norm_num : (384:ℝ)*62.192 ≤ 25600)
        (show 0 ≤ E*rho^2*(Z^2/X^(3/4:ℝ)) by positivity)
      exact b.trans_eq (by ring)

private theorem inverse_price {M N : ℕ} {X r E rho A₀ : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (E0 : 0 ≤ E) (rho0 : 0 ≤ rho) (rho1 : rho ≤ 1)
    (A₀0 : 0 ≤ A₀) (rad : 0.4949*sqrt X ≤ r) (h₀ : A₀ ≤ 4*bandwidth M N r) :
    normalizedInverse M N X E rho A₀ ≤ 140*sqrt ((M:ℝ)*E)*((M:ℝ)*N)^(5/4:ℝ)/X^(3/4:ℝ) := by
  let Z : ℝ := (M:ℝ)*N
  let U := bandwidth M N r
  let W := 5.2*Z/sqrt X
  have zp : 0 < Z := by unfold Z; positivity
  have rp : 0 < r := (by positivity : 0 < 0.4949*sqrt X).trans_le rad
  have U0 : 0 ≤ U := by unfold U bandwidth; positivity
  have uw : U ≤ W := bandwidth_le M N xp rad
  have V0 : 0 ≤ inverseCost M N X := by unfold inverseCost; positivity
  have mass : rho*A₀^2 ≤ (4*W)^2 :=
    (mul_le_mul_of_nonneg_right rho1 (sq_nonneg A₀)).trans
      (by simpa only [one_mul] using
        (pow_le_pow_left₀ A₀0 (h₀.trans (mul_le_mul_of_nonneg_left uw (by norm_num))) 2))
  have start : (normalizedInverse M N X E rho A₀)^2 ≤
      16*(E*inverseCost M N X)*W^2/sqrt (N:ℝ) := by
    unfold normalizedInverse
    rw [div_pow,sq_sqrt (by positivity)]
    calc
      _ = (E*inverseCost M N X)*(rho*A₀^2)/sqrt (N:ℝ) := by ring
      _ ≤ (E*inverseCost M N X)*(4*W)^2/sqrt (N:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mass (mul_nonneg E0 V0)) (sqrt_nonneg _)
      _ = _ := by ring
  have root := inverse_width M N np xp
  have powersZ : Z^2*sqrt Z=Z^(5/2:ℝ) := by
    rw [←rpow_natCast,sqrt_eq_rpow,←rpow_add zp]
    norm_num
  have powersX : X*sqrt X=X^(3/2:ℝ) := by
    rw [sqrt_eq_rpow,mul_comm X,←rpow_add_one xp.ne']
    norm_num
  have body : 16*(E*inverseCost M N X)*W^2/sqrt (N:ℝ) =
      (256*5.2^2*sqrt 8)*((M:ℝ)*E)*(Z^(5/2:ℝ)/X^(3/2:ℝ)) := by
    unfold W inverseCost
    rw [square_width xp]
    calc
      _ = (256*5.2^2)*((M:ℝ)*E)*(Z^2/X)*(sqrt (8*(M:ℝ)*(N:ℝ)^2/X)/sqrt (N:ℝ)) := by ring
      _ = (256*5.2^2*sqrt 8)*((M:ℝ)*E)*((Z^2*sqrt Z)/(X*sqrt X)) := by rw [root]; unfold Z; ring
      _ = _ := by rw [powersZ,powersX]
  have target : (140*sqrt ((M:ℝ)*E)*((M:ℝ)*N)^(5/4:ℝ)/X^(3/4:ℝ))^2 =
      19600*((M:ℝ)*E)*(Z^(5/2:ℝ)/X^(3/2:ℝ)) := by
    have xpow : (X^(3/4:ℝ))^2=X^(3/2:ℝ) := by rw [←rpow_natCast,←rpow_mul xp.le]; norm_num
    have zpow : (Z^(5/4:ℝ))^2=Z^(5/2:ℝ) := by rw [←rpow_natCast,←rpow_mul zp.le]; norm_num
    change (140*sqrt ((M:ℝ)*E)*Z^(5/4:ℝ)/X^(3/4:ℝ))^2 = _
    simp only [div_pow,mul_pow,xpow,zpow,sq_sqrt (by positivity : 0 ≤ (M:ℝ)*E)]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [target]
  refine start.trans ?_
  rw [body]
  have root8 : sqrt (8:ℝ) ≤ 2.829 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have coef : 256*5.2^2*sqrt (8:ℝ) ≤ 19600 :=
    (mul_le_mul_of_nonneg_left root8 (by norm_num : (0:ℝ) ≤ 256*5.2^2)).trans (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coef (by positivity)) (by positivity)

theorem normalized_prices {M N : ℕ} {X r E rho A₀ A₁ : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (E0 : 0 ≤ E) (rho0 : 0 ≤ rho) (rho1 : rho ≤ 1)
    (A₀0 : 0 ≤ A₀) (A₁0 : 0 ≤ A₁) (rad : 0.4949*sqrt X ≤ r)
    (h₀ : A₀ ≤ 4*bandwidth M N r) (h₁ : A₁ ≤ 6*(bandwidth M N r*sqrt (bandwidth M N r))) :
    normalizedPositive M N X E rho A₀ A₁ ≤ 160*sqrt ((M:ℝ)*E)*rho*(M:ℝ)^(1/2:ℝ)*N/X^(3/8:ℝ) ∧
    normalizedInverse M N X E rho A₀ ≤ 140*sqrt ((M:ℝ)*E)*((M:ℝ)*N)^(5/4:ℝ)/X^(3/4:ℝ) :=
  ⟨positive_price mp np xp E0 rho0 A₀0 A₁0 rad h₀ h₁,inverse_price mp np xp E0 rho0 rho1 A₀0 rad h₀⟩

theorem normalized_prices_room {M N : ℕ} {X r E rho A₀ A₁ : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (E0 : 0 ≤ E) (rho0 : 0 ≤ rho) (rho1 : rho ≤ 1)
    (A₀0 : 0 ≤ A₀) (A₁0 : 0 ≤ A₁) (rad : 0.4949*sqrt X ≤ r)
    (h₀ : A₀ ≤ 4*bandwidth M N r) (h₁ : A₁ ≤ 6*(bandwidth M N r*sqrt (bandwidth M N r))) :
    normalizedPositive M N X E rho A₀ A₁ ≤ 200*sqrt ((M:ℝ)*E)*rho*(M:ℝ)^(1/2:ℝ)*N/X^(3/8:ℝ) ∧
    normalizedInverse M N X E rho A₀ ≤ 300*sqrt 6*sqrt ((M:ℝ)*E)*((M:ℝ)*N)^(5/4:ℝ)/X^(3/4:ℝ) := by
  obtain ⟨pos,inv⟩ := normalized_prices mp np xp E0 rho0 rho1 A₀0 A₁0 rad h₀ h₁
  have s : (1:ℝ) ≤ sqrt 6 := (by norm_num : (1:ℝ) ≤ sqrt 1).trans (sqrt_le_sqrt (by norm_num))
  have coef : 140 ≤ (300:ℝ)*sqrt 6 := by linarith only [s]
  exact ⟨pos.trans (by gcongr; norm_num),inv.trans (by gcongr)⟩

#print axioms normalized_prices
#print axioms normalized_prices_room

end
end OppermannP2.CompleteSincBoxPrices
