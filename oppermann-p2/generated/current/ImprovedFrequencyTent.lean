import ImprovedFrequencyBlockPowers
import OppermannP2.Analytic.HeadTail.MonotoneGateTentPriceAudit
import OppermannP2.Analytic.HeadTail.HeadTailClippedPriceAudit
import Batteries.Tactic.OpenPrivate

/-! Complete signed triangular Fourier price for the odd gated rectangle.
Only the block test and three scalar powers change. -/

namespace OppermannP2.ImprovedFrequencyTent

open Finset Real LegendreP2
open MonotoneGateBlockFourierAudit (rectangle)
open ScoreSieveFrequencyRectangleExperiment (frequencyPrice)
open ScoreSieveFrequencyCutoffExperiment (fee emptyLowFee cutoff_fee empty_low_fee)
open ScoreSieveFrequencyBoxExperiment (positive)
open ImprovedFrequencyBlockPowers (powers coeff rates coeff_nonneg halfPrice threeQuartersPrice)
open ScoreSievePrefixFrequencyFeesExperiment (high_half high_one high_fiveQuarters
  low_half low_one low_fiveQuarters)
open private frequencyGap from OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyCutoffExperiment
open private doubleQ from OppermannP2.Analytic.HeadTail.ScoreSievePrefixFourierKernelExperiment

noncomputable section

theorem empty_low_fee_mono {s t : ℝ} (hst : s ≤ t) (ht : t < 2) :
    emptyLowFee s ≤ emptyLowFee t := by
  unfold emptyLowFee
  apply div_le_div_of_nonneg_left (by positivity) (frequencyGap ht)
  have ht' : s-2 ≤ t-2 := sub_le_sub_right hst 2
  exact sub_le_sub_left (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht') 1

theorem cutoff_fee_mono {s t : ℝ} (hst : s ≤ t) (ht : t < 2) : fee s ≤ fee t := by
  have low (x : ℝ) : fee x = 2*(5:ℝ)^x + emptyLowFee x*(5:ℝ)^(x-2) := by
    unfold fee emptyLowFee
    ring
  rw [low,low]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) hst) (by norm_num))
    (mul_le_mul (empty_low_fee_mono hst ht)
      (rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_right hst 2)) (by positivity)
      (by unfold emptyLowFee; positivity [frequencyGap ht]))

theorem high_threeQuarters : fee (3/4) ≤ 15.2 :=
  (cutoff_fee_mono (by norm_num : (3/4:ℝ) ≤ 1) (by norm_num)).trans high_one

theorem low_threeQuarters : emptyLowFee (3/4) ≤ 26 :=
  (empty_low_fee_mono (by norm_num : (3/4:ℝ) ≤ 1) (by norm_num)).trans low_one

def uniformPrice (M N : ℕ) (X E rho Q : ℝ) : ℝ :=
  (6.27:ℝ)*halfPrice M N X E rho*Q^(1/2:ℝ) +
    15.2*threeQuartersPrice M N X E rho*Q^(3/4:ℝ) +
    24.6*positive M N X E rho*Q^(5/4:ℝ)

def smallPrice (M N : ℕ) (X E rho Q : ℝ) : ℝ :=
  Q^2*(20.1*halfPrice M N X E rho+26*threeQuartersPrice M N X E rho+34*positive M N X E rho)

private theorem uniform_normalize (M N : ℕ) (X E rho Q : ℝ) (Q0 : 0 ≤ Q) (r0 : 0 ≤ rho) :
    (∑ s ∈ powers, coeff M N X E rho s*Q^s*fee s) ≤ uniformPrice M N X E rho Q := by
  have b1 := mul_le_mul_of_nonneg_left (show fee (1/2) ≤ 6.27 from high_half)
    (by unfold halfPrice ImprovedFrequencyBlockPowers.inverseBase ScoreSieveFrequencyBoxExperiment.diagonal
        ; positivity : 0 ≤ halfPrice M N X E rho*Q^(1/2:ℝ))
  have b2 := mul_le_mul_of_nonneg_left high_threeQuarters
    (by unfold threeQuartersPrice ImprovedFrequencyBlockPowers.inverseBase
        ; positivity : 0 ≤ threeQuartersPrice M N X E rho*Q^(3/4:ℝ))
  have b3 := mul_le_mul_of_nonneg_left (show fee (5/4) ≤ 24.6 from high_fiveQuarters)
    (by unfold positive; positivity : 0 ≤ positive M N X E rho*Q^(5/4:ℝ))
  unfold powers coeff uniformPrice
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  norm_num
  linarith only [b1,b2,b3]

private theorem small_normalize (M N : ℕ) (X E rho Q : ℝ) (r0 : 0 ≤ rho) :
    (∑ s ∈ powers, coeff M N X E rho s*Q^2*emptyLowFee s) ≤ smallPrice M N X E rho Q := by
  have b1 := mul_le_mul_of_nonneg_left (show emptyLowFee (1/2) ≤ 20.1 from low_half)
    (by unfold halfPrice ImprovedFrequencyBlockPowers.inverseBase ScoreSieveFrequencyBoxExperiment.diagonal
        ; positivity : 0 ≤ halfPrice M N X E rho*Q^2)
  have b2 := mul_le_mul_of_nonneg_left low_threeQuarters
    (by unfold threeQuartersPrice ImprovedFrequencyBlockPowers.inverseBase
        ; positivity : 0 ≤ threeQuartersPrice M N X E rho*Q^2)
  have b3 := mul_le_mul_of_nonneg_left (show emptyLowFee (5/4) ≤ 34 from low_fiveQuarters)
    (by unfold positive; positivity : 0 ≤ positive M N X E rho*Q^2)
  unfold powers coeff smallPrice
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  norm_num
  linarith only [b1,b2,b3]

/-- Sharp full Fourier price for the odd rectangle with short-dependent
long cutoffs. The inverse contribution has powers (1/2) and (3/4)
in the aspect ratio, instead of the former power (1). -/
theorem prices {width center fold M N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ width) (fp : 0 < fold) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (long : I ⊆ Ico M (2*M)) (short : ∀ n ∈ J,N ≤ n ∧ n < 2*N ∧ Odd n)
    (recip : (∑ m ∈ I,1/(m:ℝ)^2) ≤ E) (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (au : ∀ m ∈ I, ‖a m‖ ≤ 1) (bu : ∀ n ∈ J, ‖b n‖ ≤ 1)
    (fits : ∀ m ∈ I,∀ n ∈ J,0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    let Q := (M:ℝ)*N/(2*r)
    ‖rectangle width center fold I J a b stop‖ ≤
      r*min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q) := by
  intro r Q
  have rp : 0 < r := by
    have wd : 0 < halfRadius width := by unfold halfRadius; omega
    dsimp [r]
    positivity
  have qp : 0 < Q := by dsimp [Q]; positivity
  let A := coeff M N X E rho
  have A0 : ∀ s ∈ powers, 0 ≤ A s := fun s _ => coeff_nonneg M N X E rho rho0 s
  let H := ⌈5*Q⌉₊
  have hp : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have raw (K : ℕ) (kp : 0 < K) :=
    MonotoneGateTentPriceAudit.rectangle_bound_at_cutoff (M:=(M:ℝ)) (N:=(N:ℝ))
      widthTwo fp kp powers A A0 rates
      I J a b stop (fun m hm => mp.trans_le (mem_Ico.mp (long hm)).1)
      (fun n hn => np.trans_le (short n hn).1) au bu fits (by exact_mod_cast mp) (by exact_mod_cast np)
      (fun m hm => by exact_mod_cast (mem_Ico.mp (long hm)).2.le)
      (fun n hn => by exact_mod_cast (short n hn).2.1.le) tl tu
      (ImprovedFrequencyBlockPowers.block_test mp np xp I J stop long recip short density rho0)
  have qEq : (M:ℝ)*N/r = 2*Q := by unfold Q; ring
  rw [mul_min_of_nonneg _ _ rp.le]
  apply le_min
  · have estimate := raw H hp
    change _ ≤ 2*r*frequencyPrice powers A (H-1:ℕ)+(32*r/π^2)*
      ∑ s ∈ powers,A s*(((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) at estimate
    rw [doubleQ _ _ _ _ _ _ qEq] at estimate
    exact estimate.trans ((cutoff_fee qp rp.le powers A A0 rates).trans
      (mul_le_mul_of_nonneg_left (uniform_normalize M N X E rho Q qp.le rho0) rp.le))
  · have estimate := raw 1 (by decide)
    simp only [Nat.sub_self,Nat.cast_zero,Nat.cast_one] at estimate
    change _ ≤ 2*r*frequencyPrice powers A 0+(32*r/π^2)*
      ∑ s ∈ powers,A s*(((M:ℝ)*N/r)^2*(1:ℝ)^s/(1:ℝ)^2)/(1-(2:ℝ)^(s-2)) at estimate
    have norm := doubleQ powers A 1 r _ Q qEq
    simp only [Nat.cast_one] at norm
    rw [norm,empty_low_fee powers A (fun s hs => (rates s hs).1)] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left (small_normalize M N X E rho Q rho0) rp.le)

/-- Retain the small-area plateau for the half power while keeping the
uniform coefficients on the other two powers. -/
theorem mixed_price {D U P Q : ℝ} (d0 : 0 ≤ D) (u0 : 0 ≤ U) (p0 : 0 ≤ P) (qp : 0 < Q) :
    min (6.27*D*Q^(1/2:ℝ)+15.2*U*Q^(3/4:ℝ)+24.6*P*Q^(5/4:ℝ))
        (Q^2*(20.1*D+26*U+34*P)) ≤
      6.27*D*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))+
        15.2*U*Q^(3/4:ℝ)+24.6*P*Q^(5/4:ℝ) := by
  by_cases small : Q ≤ 1
  · let V := U*Q^(3/4:ℝ)/Q
    have v0 : 0 ≤ V := by unfold V; positivity
    have uv : U ≤ V := by
      apply (le_div_iff₀ qp).mpr
      apply mul_le_mul_of_nonneg_left _ u0
      simpa using rpow_le_rpow_of_exponent_ge qp small (by norm_num : (3/4:ℝ) ≤ 1)
    have eq : 15.2*V*Q = 15.2*U*Q^(3/4:ℝ) := by unfold V; field_simp
    have old := HeadTailDiagonal.mixed_price d0 v0 p0 qp
    rw [eq] at old
    refine (min_le_min le_rfl ?_).trans old
    gcongr
  · have cq : 1 ≤ (11/5:ℝ)*Q := by linarith only [le_of_not_ge small]
    rw [min_eq_left (one_le_rpow cq (by norm_num)),mul_one]
    exact min_le_left _ _

theorem kernel_mixed_price (M N : ℕ) (X E rho Q : ℝ) (rho0 : 0 ≤ rho) (qp : 0 < Q) :
    min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q) ≤
      6.27*halfPrice M N X E rho*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))+
        15.2*threeQuartersPrice M N X E rho*Q^(3/4:ℝ)+24.6*positive M N X E rho*Q^(5/4:ℝ) := by
  have d0 : 0 ≤ halfPrice M N X E rho := by
    unfold halfPrice ImprovedFrequencyBlockPowers.inverseBase ScoreSieveFrequencyBoxExperiment.diagonal
    positivity
  have u0 : 0 ≤ threeQuartersPrice M N X E rho := by
    unfold threeQuartersPrice ImprovedFrequencyBlockPowers.inverseBase
    positivity
  have p0 : 0 ≤ positive M N X E rho := by unfold positive; positivity
  exact mixed_price d0 u0 p0 qp

#print axioms cutoff_fee_mono
#print axioms prices

end
end OppermannP2.ImprovedFrequencyTent
