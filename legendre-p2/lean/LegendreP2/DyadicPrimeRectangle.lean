module

public import LegendreP2.DyadicTruncatedRectangle

@[expose] public section

namespace LegendreP2.TentFourier
open Finset Real DyadicSpacing
noncomputable section

def primeUpper (j : ℕ) := min (4/15:ℝ) (0.385*min 1 ((200:ℝ)/(69*j)))
def primeLower (j : ℕ) := min (4/3:ℝ) (pow2 (-(j:ℝ)/8)+(1600:ℝ)/(207*j))

theorem prime_spacing_bits (bt : ExceptionalMean.BrunTitchmarsh) {j l : ℕ} (pos : 0<j)
    (hl : 0<l) (B : Finset ℕ) (pr : ∀p∈B,p.Prime) :
    (∑v∈gaps B l (2^j),positive (2^j) v) ≤ (2:ℝ)^j*primeUpper j ∧
    (∑v∈gaps B l (2^j),negative (2^j) v) ≤ √((2:ℝ)^j)*primeLower j := by
  have jp:=Nat.cast_pos (α:=ℝ).mpr pos
  have rb : 1<(2:ℕ)^j := one_lt_pow₀ (by decide) pos.ne'
  have both:=prime bt rb hl B pr
  push_cast at both
  rw [Real.log_pow] at both
  have lgn : 0<log (2:ℝ) := log_pos (by norm_num)
  have lg : 0.69*(j:ℝ)≤j*log 2 := by
    rw [mul_comm];apply mul_le_mul_of_nonneg_left _ jp.le;linarith only [Real.log_two_gt_d9]
  have h1 : 2/((j:ℝ)*log 2)≤200/(69*j) := by
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by positivity) lg).trans_eq;ring
  have h2 : 16/(3*((j:ℝ)*log 2))≤1600/(207*j) := by
    have lb:=mul_le_mul_of_nonneg_left lg (by norm_num : (0:ℝ)≤3)
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤16) (by positivity) lb).trans_eq;ring
  have power : ((2:ℝ)^j)^(-(1/8):ℝ)=pow2 (-(j:ℝ)/8) := by
    unfold pow2;rw [←Real.rpow_natCast (2:ℝ) j,←Real.rpow_mul (by norm_num)];congr 1;ring
  constructor
  · apply both.1.trans;apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (min_le_min le_rfl h1) (by norm_num))
  · apply both.2.trans;apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    rw [power];exact min_le_min le_rfl (add_le_add le_rfl h2)

theorem truncated_prime (bt : ExceptionalMean.BrunTitchmarsh) {n p t j : ℕ}
    (big : 200≤n) (jpos : 0<j) (jr : j≤p) (A B : Finset ℕ) (u v : ℕ→ℝ)
    (asub : A⊆Ico (2^t) (2*2^t)) (bsub : B⊆Ico (2^p) (2*2^p))
    (pr : ∀p∈B,p.Prime) (ab : ∀m∈A,|u m|≤1) (bb : ∀l∈B,|v l|≤1)
    {ρ σ h : ℝ} (rho : 0≤ρ) (sigma : 0≤σ)
    (ac : (A.card:ℝ)≤σ*(2:ℝ)^t) (bc : (B.card:ℝ)≤ρ*(2:ℝ)^p)
    (height : pow2 (h/2)≤windowScale n) :
    |DyadicBlockMachine.rectangle n A B u v|≤windowScale n*
      √(((1+(2:ℝ)^j/(2:ℝ)^p)*σ*ρ)*truncatedPrice p t j h (primeUpper j) (primeLower j)) :=
  truncated_rectangle big jr A B u v asub bsub ab bb (by unfold primeUpper;positivity)
    (by unfold primeLower pow2;positivity) rho sigma ac bc height
    (fun l h=>prime_spacing_bits bt jpos (pr l h).pos B pr)

end
end LegendreP2.TentFourier
