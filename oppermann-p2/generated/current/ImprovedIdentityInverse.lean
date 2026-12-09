import ImprovedFrequencyTent

/-! Normalize the improved Möbius-identity inverse price in physical
radius. Positive and diagonal terms can be kept separate when summing boxes. -/

namespace OppermannP2.ImprovedIdentityInverse

open Finset Real LegendreP2
open MonotoneGateBlockFourierAudit (rectangle)
open ScoreSieveFrequencyBoxExperiment (diagonal positive)
open ImprovedFrequencyBlockPowers (inverseBase halfPrice threeQuartersPrice)
open DeterminantCorrelation (inverseCost)

noncomputable section

private theorem sqrt_sqrt_rpow {x : ℝ} (hx : 0 ≤ x) : sqrt (sqrt x) = x^(1/4:ℝ) := by
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hx]
  norm_num

private theorem inverse_base_identity (M N : ℕ) {X rho : ℝ} (mp : 0 < M) (xp : 0 < X) :
    inverseBase M N (X/2) (1/(4*M)) rho =
      4*rho*((M:ℝ)^(1/4:ℝ)*(N:ℝ)^(1/2:ℝ)/X^(1/4:ℝ)) := by
  have mR : (0:ℝ) < M := by exact_mod_cast mp
  have coeff : (1/(4*(M:ℝ)))*(16*M)=4 := by field_simp; norm_num
  have inside : (8*(M:ℝ)*(N:ℝ)^2)/(X/2) = 16*((M:ℝ)*(N:ℝ)^2/X) := by ring
  unfold inverseBase inverseCost
  rw [← mul_assoc (1/(4*(M:ℝ))),coeff,inside,sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    sqrt_sqrt_rpow (by positivity),mul_rpow (by norm_num : (0:ℝ) ≤ 16) (by positivity)]
  have num : (16:ℝ)^(1/4:ℝ) = 2 := by
    rw [← sqrt_sqrt_rpow (by norm_num : (0:ℝ) ≤ 16)]
    norm_num
  rw [num,show sqrt (4:ℝ) = 2 by norm_num,div_rpow (by positivity) xp.le,
    mul_rpow mR.le (by positivity),← rpow_natCast,← rpow_mul (Nat.cast_nonneg N)]
  norm_num
  ring

/-- The contribution of the two inverse powers after dividing the
identity rectangle's `r/2` price by the physical radius `r`. -/
def normalizedPrice (M N : ℕ) (X r rho : ℝ) : ℝ :=
  let Q := (M:ℝ)*N/r
  (6.27*sqrt 2*inverseBase M N (X/2) (1/(4*M)) rho*Q^(1/2:ℝ) +
    15.2*threeQuartersPrice M N (X/2) (1/(4*M)) rho*Q^(3/4:ℝ))/2

theorem normalized_price_eq (M N : ℕ) {X r rho : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (rp : 0 < r) :
    normalizedPrice M N X r rho =
      (2*sqrt 2*6.27*rho)*((M:ℝ)^(3/4:ℝ)*N)/(r^(1/2:ℝ)*X^(1/4:ℝ)) +
      (4*15.2*rho)*((M:ℝ)*N)/(r^(3/4:ℝ)*X^(1/4:ℝ)) := by
  have mR : (0:ℝ) < M := by exact_mod_cast mp
  have nR : (0:ℝ) < N := by exact_mod_cast np
  have mn_pow (s : ℝ) : ((M:ℝ)*N/r)^s = ((M:ℝ)^s*(N:ℝ)^s)/r^s := by
    rw [div_rpow (by positivity) rp.le,mul_rpow mR.le nR.le]
  have mHalf : (M:ℝ)^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ) = (M:ℝ)^(3/4:ℝ) := by
    rw [← rpow_add mR]; norm_num
  have mThree : (M:ℝ)^(1/4:ℝ)*(M:ℝ)^(3/4:ℝ) = M := by
    rw [← rpow_add mR]; norm_num
  have nHalf : (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ) = N := by
    rw [← rpow_add nR]; norm_num
  have nThree : ((N:ℝ)^(1/2:ℝ)*(N:ℝ)^(3/4:ℝ))/(N:ℝ)^(1/4:ℝ) = N := by
    rw [← rpow_add nR,← rpow_sub nR]; norm_num
  simp only [normalizedPrice,threeQuartersPrice]
  rw [inverse_base_identity M N mp xp,mn_pow,mn_pow]
  calc
    _ = (2*sqrt 2*6.27*rho)*(((M:ℝ)^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ))*
        ((N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ)))/(r^(1/2:ℝ)*X^(1/4:ℝ)) +
      (4*15.2*rho)*(((M:ℝ)^(1/4:ℝ)*(M:ℝ)^(3/4:ℝ))*
        ((N:ℝ)^(1/2:ℝ)*(N:ℝ)^(3/4:ℝ)/(N:ℝ)^(1/4:ℝ)))/(r^(3/4:ℝ)*X^(1/4:ℝ)) := by ring
    _ = _ := by rw [mHalf,mThree,nHalf,nThree]

/-- The (M^{3/4}N X^{-1/2}) and (MN X^{-5/8}) shapes used in the
box sums. This uses only a lower bound on the physical tent radius. -/
theorem normalized_price_le (M N : ℕ) {X r rho lam : ℝ}
    (mp : 0 < M) (np : 0 < N) (xp : 0 < X) (lam0 : 0 < lam) (rho0 : 0 ≤ rho)
    (radius : lam*sqrt X ≤ r) :
    normalizedPrice M N X r rho ≤
      (2*sqrt 2*6.27*rho)*((M:ℝ)^(3/4:ℝ)*N)/(lam^(1/2:ℝ)*X^(1/2:ℝ)) +
      (4*15.2*rho)*((M:ℝ)*N)/(lam^(3/4:ℝ)*X^(5/8:ℝ)) := by
  have base0 : 0 < lam*sqrt X := by positivity
  have rp := base0.trans_le radius
  have den (s : ℝ) (s0 : 0 ≤ s) :
      lam^s*X^(s/2+1/4) ≤ r^s*X^(1/4:ℝ) := by
    have le := rpow_le_rpow base0.le radius s0
    have eq : (lam*sqrt X)^s = lam^s*X^(s/2) := by
      rw [mul_rpow lam0.le (sqrt_nonneg _),sqrt_eq_rpow,← rpow_mul xp.le]
      congr 2
      ring
    rw [eq] at le
    rw [rpow_add xp]
    calc
      _ = (lam^s*X^(s/2))*X^(1/4:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right le (by positivity)
  rw [normalized_price_eq M N mp np xp rp]
  apply add_le_add
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    simpa only [show (1/2:ℝ)/2+1/4=1/2 by norm_num] using den (1/2) (by norm_num)
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    simpa only [show (3/4:ℝ)/2+1/4=5/8 by norm_num] using den (3/4) (by norm_num)

/-- The exact rectangle price retains the square-root dependence on
the long-axis energy so disjoint columns can be charged together. -/
def normalizedEnergyPrice (M N : ℕ) (X r rho E : ℝ) : ℝ :=
  let Q := (M:ℝ)*N/r
  (6.27/4)*diagonal M N E*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) +
    (24.6/2)*positive M N (X/2) E rho*Q^(5/4:ℝ) +
    (6.27*sqrt 2*inverseBase M N (X/2) E rho*Q^(1/2:ℝ) +
      15.2*threeQuartersPrice M N (X/2) E rho*Q^(3/4:ℝ))/2

theorem normalized_energy_scale (M N : ℕ) (X r rho E : ℝ) {c : ℝ} (c0 : 0 ≤ c) :
    normalizedEnergyPrice M N X r rho (c*E) = sqrt c*normalizedEnergyPrice M N X r rho E := by
  have d : diagonal M N (c*E) = sqrt c*diagonal M N E := by
    unfold diagonal
    rw [show c*E*M*2*(4+log (N:ℝ)/2)/N = c*(E*M*2*(4+log (N:ℝ)/2)/N) by ring,sqrt_mul c0]
  have p : positive M N (X/2) (c*E) rho = sqrt c*positive M N (X/2) E rho := by
    unfold positive
    rw [show c*E*32*sqrt (2*(X/2)/(M*N)) = c*(E*32*sqrt (2*(X/2)/(M*N))) by ring,sqrt_mul c0]
    ring
  have i : inverseBase M N (X/2) (c*E) rho = sqrt c*inverseBase M N (X/2) E rho := by
    unfold inverseBase
    rw [mul_assoc (c:ℝ),sqrt_mul c0]
    ring
  unfold normalizedEnergyPrice threeQuartersPrice
  rw [d,p,i]
  ring

/-- Complete Möbius-identity tent rectangle. Its diagonal keeps the
small-area clip, the positive term stays in the existing uniform price,
and the two inverse terms use the improved physical-radius normalization. -/
theorem rectangle_energy_price {width center M N : ℕ} {X rho E : ℝ}
    (widthTwo : 2 ≤ width) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (long : I ⊆ Ico M (2*M)) (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E)
    (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (au : ∀ m ∈ I, ‖a m‖ ≤ 1) (bu : ∀ d ∈ J, ‖b d‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ d ∈ J, 0 < m*d ∧ Odd (m*d) ∧ m*d ≤ center)
    (tl : (X/2)/2 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius width)/2 ≤ X/2) :
    let r : ℝ := halfRadius width
    let Q := (M:ℝ)*N/r
    ‖rectangle width center 1 I J a b stop‖ ≤ r*normalizedEnergyPrice M N X r rho E := by
  intro r Q
  have rNat : 0 < halfRadius width := by unfold halfRadius; omega
  have rp : 0 < r := Nat.cast_pos.mpr rNat
  have qp : 0 < Q := by dsimp [Q]; positivity
  have source := ImprovedFrequencyTent.prices (fold := 1) (X := X/2) (E := E) widthTwo (by decide)
    mp np (by positivity) I J a b stop long short recip density rho0 au bu
    (by simpa only [one_mul] using fits) (by simpa using tl) (by simpa using tu)
  simp only [Nat.mul_one,Nat.cast_ofNat] at source
  change ‖rectangle width center 1 I J a b stop‖ ≤ r/2 *
    min (ImprovedFrequencyTent.uniformPrice M N (X/2) E rho (M*N/(2*(r/2))))
      (ImprovedFrequencyTent.smallPrice M N (X/2) E rho (M*N/(2*(r/2)))) at source
  rw [show 2*(r/2) = r by ring] at source
  have step := ImprovedFrequencyTent.kernel_mixed_price M N (X/2) E rho Q rho0 qp
  refine source.trans ((mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ r/2)).trans ?_)
  let C := min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))
  let D := diagonal M N E
  let V := inverseBase M N (X/2) E rho
  let U := threeQuartersPrice M N (X/2) E rho
  let P := positive M N (X/2) E rho
  have halfInv0 : 0 ≤ 6.27*sqrt 2*V*Q^(1/2:ℝ) := by
    unfold V inverseBase
    positivity
  have halfInv := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (((11/5:ℝ)*Q)^(3/2:ℝ))) halfInv0
  rw [mul_one] at halfInv
  change 6.27*sqrt 2*V*Q^(1/2:ℝ)*C ≤ _ at halfInv
  show
      r/2*(6.27*(D/2+sqrt 2*V)*Q^(1/2:ℝ)*C +
        15.2*U*Q^(3/4:ℝ)+24.6*P*Q^(5/4:ℝ)) ≤
        r*normalizedEnergyPrice M N X r rho E
  calc
    _ = r/2*(6.27*(D/2)*Q^(1/2:ℝ)*C +
      6.27*sqrt 2*V*Q^(1/2:ℝ)*C+15.2*U*Q^(3/4:ℝ)+24.6*P*Q^(5/4:ℝ)) := by ring
    _ ≤ r/2*(6.27*(D/2)*Q^(1/2:ℝ)*C +
      6.27*sqrt 2*V*Q^(1/2:ℝ)+15.2*U*Q^(3/4:ℝ)+24.6*P*Q^(5/4:ℝ)) := by
      gcongr
    _ = _ := by simp only [normalizedEnergyPrice]; unfold Q C D P V U; ring

/-- Complete Möbius-identity tent rectangle. Its diagonal keeps the
small-area clip, the positive term stays in the existing uniform price,
and the two inverse terms use the improved physical-radius normalization. -/
theorem rectangle_price_exact {width center M N : ℕ} {X rho : ℝ}
    (widthTwo : 2 ≤ width) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (long : I ⊆ Ico M (2*M)) (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ (1:ℝ)/(4*M))
    (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (au : ∀ m ∈ I, ‖a m‖ ≤ 1) (bu : ∀ d ∈ J, ‖b d‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ d ∈ J, 0 < m*d ∧ Odd (m*d) ∧ m*d ≤ center)
    (tl : (X/2)/2 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius width)/2 ≤ X/2) :
    let r : ℝ := halfRadius width
    let Q := (M:ℝ)*N/r
    let E : ℝ := 1/(4*M)
    ‖rectangle width center 1 I J a b stop‖ ≤ r*(
      (6.27/4)*diagonal M N E*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) +
      (24.6/2)*positive M N (X/2) E rho*Q^(5/4:ℝ) +
      normalizedPrice M N X r rho) := by
  exact rectangle_energy_price widthTwo mp np xp I J a b stop long short recip density rho0
    au bu fits tl tu

theorem rectangle_price {width center M N : ℕ} {X rho lam : ℝ}
    (widthTwo : 2 ≤ width) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (long : I ⊆ Ico M (2*M)) (short : ∀ d ∈ J, N ≤ d ∧ d < 2*N ∧ Odd d)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ (1:ℝ)/(4*M))
    (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (au : ∀ m ∈ I, ‖a m‖ ≤ 1) (bu : ∀ d ∈ J, ‖b d‖ ≤ 1)
    (fits : ∀ m ∈ I, ∀ d ∈ J, 0 < m*d ∧ Odd (m*d) ∧ m*d ≤ center)
    (tl : (X/2)/2 ≤ (center:ℝ)/2) (tu : ((center:ℝ)+2*halfRadius width)/2 ≤ X/2)
    (lam0 : 0 < lam) (radius : lam*sqrt X ≤ (halfRadius width:ℝ)) :
    let r : ℝ := halfRadius width
    let Q := (M:ℝ)*N/r
    let E : ℝ := 1/(4*M)
    ‖rectangle width center 1 I J a b stop‖ ≤ r*(
      (6.27/4)*diagonal M N E*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) +
      (24.6/2)*positive M N (X/2) E rho*Q^(5/4:ℝ) +
      (2*sqrt 2*6.27*rho)*((M:ℝ)^(3/4:ℝ)*N)/(lam^(1/2:ℝ)*X^(1/2:ℝ)) +
      (4*15.2*rho)*((M:ℝ)*N)/(lam^(3/4:ℝ)*X^(5/8:ℝ))) := by
  intro r Q E
  have upper := rectangle_price_exact widthTwo mp np xp I J a b stop long short recip
    density rho0 au bu fits tl tu
  dsimp only at upper
  refine upper.trans ?_
  have inverse := normalized_price_le M N mp np xp lam0 rho0 radius
  have rp : 0 ≤ r := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl inverse) rp).trans_eq (by ring)

#print axioms normalized_price_eq
#print axioms normalized_price_le
#print axioms rectangle_energy_price
#print axioms normalized_energy_scale
#print axioms rectangle_price_exact
#print axioms rectangle_price

end
end OppermannP2.ImprovedIdentityInverse
