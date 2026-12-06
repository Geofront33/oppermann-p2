import OppermannP2.Analytic.HeadTail.ScoreSievePrefixFourierKernelExperiment
import OppermannP2.Analytic.HeadTail.ScoreSievePrefixBoxMomentsExperiment

/-! The single-box Fourier fees become three monomials in the physical
box endpoints. These are the inputs to the occupied-box collector. -/

namespace OppermannP2.ScoreSievePrefixPointwiseMomentsExperiment

open Real Finset
open ScoreSieveFrequencyBoxExperiment ScoreSievePrefixFourierKernelExperiment

private theorem quarter_sqrt {x : ℝ} (hx : 0 ≤ x) : sqrt (sqrt x) = x^(1/4:ℝ) := by
  rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul hx]
  norm_num

private theorem log_gcd_pos (N : ℕ) (hn : 0<N) : 0 ≤ 4+log (N:ℝ)/2 := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  linarith only [log_nonneg h]

/-- The diagonal is independent of the short length except for its
logarithmic odd gcd moment. -/
theorem diagonal_moment {M N : ℕ} (mp : 0<M) (np : 0<N) {eta y : ℝ}
    (eta0 : 0≤eta) (yp : 0<y) :
    diagonal M N (eta^2/M)*((M:ℝ)*N/y)^(1/2:ℝ) =
      eta*sqrt (2*(4+log (N:ℝ)/2))*sqrt ((M:ℝ)/y) := by
  have m : (0:ℝ)<M := by exact_mod_cast mp
  have n : (0:ℝ)<N := by exact_mod_cast np
  have g := log_gcd_pos N np
  let G : ℝ := 4+log (N:ℝ)/2
  change diagonal M N (eta^2/M)*((M:ℝ)*N/y)^(1/2:ℝ) = eta*sqrt (2*G)*sqrt ((M:ℝ)/y)
  unfold diagonal
  rw [←sqrt_eq_rpow,←sqrt_mul (by positivity [g] : 0≤eta^2/M*(M:ℝ)*2*(4+log (N:ℝ)/2)/N)]
  calc
    _ = sqrt (eta^2*(2*G*((M:ℝ)/y))) := by
      congr 1
      unfold G
      field_simp [m.ne',n.ne',yp.ne']
    _ = _ := by rw [sqrt_mul (sq_nonneg eta),sqrt_sq eta0,sqrt_mul (by positivity [g] : 0≤2*G),mul_assoc]

/-- The first vdC term carries the short-axis density linearly and has
physical weights `M^(1/2) N`. -/
theorem positive_moment {M N : ℕ} (mp : 0<M) (np : 0<N) {X eta y rho : ℝ}
    (xp : 0<X) (eta0 : 0≤eta) (yp : 0<y) :
    positive M N X (eta^2/M) rho*((M:ℝ)*N/y)^(5/4:ℝ) =
      eta*rho*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/y^(5/4:ℝ) := by
  have m : (0:ℝ)<M := by exact_mod_cast mp
  have n : (0:ℝ)<N := by exact_mod_cast np
  have first : eta^2/(M:ℝ)*32*sqrt (2*X/(M*N)) =
      eta^2*(32*sqrt 2*sqrt X/((M:ℝ)*sqrt M*sqrt N)) := by
    rw [sqrt_div (by positivity),sqrt_mul (by norm_num : (0:ℝ)≤2),sqrt_mul m.le]
    ring
  have mm : sqrt ((M:ℝ)*sqrt M) = (M:ℝ)^(3/4:ℝ) := by
    rw [sqrt_mul m.le,quarter_sqrt m.le,sqrt_eq_rpow,←rpow_add m]
    norm_num
  have joinM : (M:ℝ)^(5/4:ℝ) = (M:ℝ)^(3/4:ℝ)*(M:ℝ)^(1/2:ℝ) := by rw [←rpow_add m]; norm_num
  have joinN : (N:ℝ)^(5/4:ℝ) = (N:ℝ)^(1/4:ℝ)*(N:ℝ) := by rw [←rpow_add_one n.ne']; norm_num
  unfold positive
  rw [first,sqrt_mul (sq_nonneg eta),sqrt_sq eta0,sqrt_div (by positivity),
    sqrt_mul (by positivity : 0≤32*sqrt (2:ℝ)),quarter_sqrt xp.le,
    sqrt_mul (by positivity : 0≤(M:ℝ)*sqrt M),mm,quarter_sqrt n.le,
    div_rpow (by positivity : 0≤(M:ℝ)*N) yp.le,mul_rpow m.le n.le,joinM,joinN]
  field_simp [rpow_pos_of_pos m (3/4:ℝ),rpow_pos_of_pos n (1/4:ℝ)]

/-- The inverse vdC term needs only the integer determinant gap. Its
physical weights are `M^(5/4) N^(3/2)`. -/
theorem inverse_moment {M N : ℕ} (mp : 0<M) (np : 0<N) {X eta y rho : ℝ}
    (xp : 0<X) (eta0 : 0≤eta) (_yp : 0<y) :
    inverse M N X (eta^2/M) rho*((M:ℝ)*N/y) =
      eta*rho*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(y*X^(1/4:ℝ)) := by
  have m : (0:ℝ)<M := by exact_mod_cast mp
  have n : (0:ℝ)<N := by exact_mod_cast np
  have first : eta^2/(M:ℝ)*16*M*sqrt (8*M*(N:ℝ)^2/X) =
      eta^2*(16*sqrt 8*sqrt M*N/sqrt X) := by
    rw [sqrt_div (by positivity),sqrt_mul (by positivity : 0≤8*(M:ℝ)),
      sqrt_mul (by norm_num : (0:ℝ)≤8),sqrt_sq n.le]
    field_simp [m.ne']
  have joinM : (M:ℝ)^(5/4:ℝ) = (M:ℝ)^(1/4:ℝ)*(M:ℝ) := by rw [←rpow_add_one m.ne']; norm_num
  have joinN : (N:ℝ)^(3/2:ℝ) = sqrt (N:ℝ)*(N:ℝ) := by rw [sqrt_eq_rpow,←rpow_add_one n.ne']; norm_num
  unfold inverse
  rw [first,sqrt_mul (sq_nonneg eta),sqrt_sq eta0,sqrt_div (by positivity),
    sqrt_mul (by positivity : 0≤16*sqrt (8:ℝ)*sqrt M),
    sqrt_mul (by positivity : 0≤16*sqrt (8:ℝ)),quarter_sqrt m.le,quarter_sqrt xp.le,joinM,joinN]
  ring

/-- A single box law gives exact spatial powers for the three Fourier
terms with the uniform one-cut fees already substituted. -/
theorem uniform_price_physical {M N : ℕ} (mp : 0<M) (np : 0<N) {X eta y rho : ℝ}
    (xp : 0<X) (eta0 : 0≤eta) (yp : 0<y) :
    uniformPrice M N X (eta^2/M) rho ((M:ℝ)*N/y) =
      6.27*(eta*sqrt (2*(4+log (N:ℝ)/2))*sqrt ((M:ℝ)/y)) +
      15.2*(eta*rho*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(y*X^(1/4:ℝ))) +
      24.6*(eta*rho*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/y^(5/4:ℝ)) := by
  unfold uniformPrice
  rw [mul_assoc (6.27:ℝ),mul_assoc (15.2:ℝ),mul_assoc (24.6:ℝ),
    diagonal_moment mp np eta0 yp,inverse_moment mp np xp eta0 yp,positive_moment mp np xp eta0 yp]

/-- Two rates for the same deficit coordinates. The positive vdC
moment uses equal rates. The inverse vdC term needs rates `2^1.25`
and `2^.25`. Neither needs a per-height box list. -/
theorem weighted_moment (T : Finset (ℕ×ℕ)) (rho : (ℕ×ℕ)→ℝ) {D U : ℕ}
    {q p a b : ℝ} (qp : 1<q) (pp : 1<p) (a0 : 0≤a) (b0 : 0≤b)
    (degree : ∀ k∈T,k.1+k.2≤D) (upper : ∀ k∈T,k.2≤U)
    (density : ∀ k∈T,rho k≤a*((U-k.2:ℕ):ℝ)+b) :
    let r := q⁻¹
    let s := p⁻¹
    (∑ k∈T,rho k*q^(k.1+k.2)*p^k.2) ≤
      q^D*p^U*((a*s/(1-s)^2+b/(1-s))/(1-r)) := by
  intro r s
  let ix (k : ℕ×ℕ) := (D-(k.1+k.2),U-k.2)
  have q0 : 0<q := by linarith only [qp]
  have p0 : 0<p := by linarith only [pp]
  have r0 : 0≤r := by dsimp [r]; positivity
  have s0 : 0 ≤ s := by dsimp [s]; positivity
  have r1 : r<1 := inv_lt_one_of_one_lt₀ qp
  have s1 : s<1 := inv_lt_one_of_one_lt₀ pp
  have index_inj : Set.InjOn ix T := by
    intro k hk l hl same
    have h1 := congrArg Prod.fst same
    have h2 := congrArg Prod.snd same
    have d1 := degree k hk
    have d2 := degree l hl
    have u1 := upper k hk
    have u2 := upper l hl
    change D-(k.1+k.2)=D-(l.1+l.2) at h1
    change U-k.2=U-l.2 at h2
    exact Prod.ext (by omega) (by omega)
  have power (z : ℝ) (z0 : 0<z) {i h : ℕ} (le : i≤h) : z^i=z^h*(z⁻¹)^(h-i) := by
    rw [show h=i+(h-i) by omega,pow_add]
    rw [show i+(h-i)-i=h-i by omega,inv_pow]
    field_simp
  have point (k : ℕ×ℕ) (hk : k∈T) :
      q^(k.1+k.2)*p^k.2 = q^D*p^U*(r^(ix k).1*s^(ix k).2) := by
    dsimp [ix,r,s]
    rw [power q q0 (degree k hk),power p p0 (upper k hk)]
    ring
  calc
    _ ≤ ∑ k∈T,(a*((U-k.2:ℕ):ℝ)+b)*q^(k.1+k.2)*p^k.2 := by
      exact sum_le_sum fun k hk=>mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (density k hk) (by positivity)) (by positivity)
    _ = q^D*p^U*∑ k∈T.image ix,r^k.1*((a*(k.2:ℝ)+b)*s^k.2) := by
      rw [sum_image index_inj,mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mul_assoc,point k hk]
      change _ = q^D*p^U*(r^(ix k).1*((a*((U-k.2:ℕ):ℝ)+b)*s^(ix k).2))
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ScoreSievePrefixBoxMomentsExperiment.affine_geometric_tail (T.image ix) r0 r1 s0 s1 a0 b0)
      (by positivity)

#print axioms diagonal_moment
#print axioms positive_moment
#print axioms inverse_moment
#print axioms uniform_price_physical
#print axioms weighted_moment

end OppermannP2.ScoreSievePrefixPointwiseMomentsExperiment
