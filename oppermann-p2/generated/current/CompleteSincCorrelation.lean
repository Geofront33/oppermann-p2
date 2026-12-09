import SincMixedCorrelation
import CompleteKernelCorrelation

/-! Apply independent sinc expansions to an actual long-axis interval.
The original kernel stays intact for equal frequencies. -/

namespace OppermannP2.CompleteSincCorrelation

open Finset Real LegendreP2.Bilinear SincSecondMode
open CompleteKernelCorrelation (shiftedPhase shifted_weighted_correlation)
open scoped ComplexConjugate

noncomputable section

def oddCoordinate (j : ℕ) : ℝ := 2*(j:ℝ)+1

def cellMode (t r : ℝ) (k d : ℤ) (j : ℕ) : ℂ :=
  normalizedMode (t*((k:ℝ)/d)/oddCoordinate j) ((r/2)*((k:ℝ)/d)/oddCoordinate j)

def cutoff (P N : ℕ) (r : ℝ) : ℝ := 16*(P:ℝ)*N/(π*r)

def envelope (U : ℝ) (k : ℤ) : ℝ := min 1 ((U/|(k:ℝ)|)^2)

private def useAverage (U : ℝ) (k : ℤ) : Bool := decide (|(k:ℝ)| ≤ U)

private def factor (P : ℕ) (r f : ℝ) (low : Bool) : ℝ :=
  if low then 1 else (4*(P:ℝ)/(π*(r/2)*f))^2

private def longWeight (P j : ℕ) (low : Bool) : ℝ :=
  if low then 1 else (oddCoordinate j/(4*(P:ℝ)))^2

private theorem longWeight_properties {P T : ℕ} (p : 0 < P) (hT : T ≤ 2*P) (low : Bool) :
    (∀ j, 0 ≤ longWeight P j low) ∧ Monotone (fun j => longWeight P j low) ∧
      longWeight P (T-1) low ≤ 1 := by
  cases low
  · have Pp : (0:ℝ) < P := Nat.cast_pos.mpr p
    have positive (j : ℕ) : 0 ≤ oddCoordinate j/(4*(P:ℝ)) := by unfold oddCoordinate; positivity
    have mono : Monotone oddCoordinate := by
      intro i j hij
      unfold oddCoordinate
      exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by norm_num)) 1
    refine ⟨fun _ => sq_nonneg _,fun a b hab => pow_le_pow_left₀ (positive a)
      (div_le_div_of_nonneg_right (mono hab) (by positivity)) 2,?_⟩
    have jcap : (↑(T-1):ℝ) ≤ 2*(P:ℝ)-1 := by
      have h : T-1+1 ≤ 2*P := by omega
      have cast : (↑(T-1):ℝ)+1 ≤ 2*(P:ℝ) := by exact_mod_cast h
      linarith only [cast]
    have bound : oddCoordinate (T-1)/(4*(P:ℝ)) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      unfold oddCoordinate
      linarith only [jcap]
    exact (pow_le_pow_left₀ (positive _) bound 2).trans_eq (one_pow 2)
  · simp [longWeight,monotone_const]

private theorem factor_bound {P N : ℕ} {r : ℝ} {k d : ℤ}
    (pp : 0 < P) (np : 0 < N) (rp : 0 < r) (kn : k ≠ 0)
    (dl : (N:ℝ) ≤ (d:ℝ)) (du : (d:ℝ) ≤ 2*(N:ℝ)) :
    factor P r ((k:ℝ)/d) (useAverage (cutoff P N r) k) ≤ envelope (cutoff P N r) k := by
  have kabs : 0 < |(k:ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr kn)
  have dp : (0:ℝ) < d := (Nat.cast_pos.mpr np).trans_le dl
  by_cases low : |(k:ℝ)| ≤ cutoff P N r
  · have q : (1:ℝ) ≤ cutoff P N r / |(k:ℝ)| := (le_div_iff₀ kabs).mpr (by simpa using low)
    have square := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) q 2
    simp [factor,useAverage,low,envelope,min_eq_left (by simpa only [one_pow] using square)]
  · have q := (div_le_one kabs).mpr (le_of_not_ge low)
    have nonneg : 0 ≤ cutoff P N r / |(k:ℝ)| := by unfold cutoff; positivity
    have square := pow_le_pow_left₀ nonneg q 2
    simp only [factor,useAverage,low,decide_false,Bool.false_eq_true,ite_false,envelope,
      min_eq_right (by simpa only [one_pow] using square)]
    have absRatio : |4*(P:ℝ)/(π*(r/2)*((k:ℝ)/d))| = 8*(P:ℝ)*d/(π*r*|(k:ℝ)|) := by
      rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ 4*(P:ℝ)),abs_mul,
        abs_of_pos (show 0 < π*(r/2) by positivity),abs_div,abs_of_pos dp]
      field_simp
      norm_num
    have upper : |4*(P:ℝ)/(π*(r/2)*((k:ℝ)/d))| ≤ cutoff P N r/|(k:ℝ)| := by
      rw [absRatio,cutoff,div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have Pp : (0:ℝ) < P := Nat.cast_pos.mpr pp
      nlinarith only [mul_le_mul_of_nonneg_left du (by positivity : 0 ≤ 8*(P:ℝ))]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) upper 2

private theorem cellMode_factor {P : ℕ} {r t : ℝ} {k d : ℤ} (j : ℕ) (low : Bool)
    (pp : 0 < P) (rp : 0 < r) (kp : k ≠ 0) (dp : (0:ℝ) < d) :
    cellMode t r k d j = ((factor P r ((k:ℝ)/d) low * longWeight P j low:ℝ):ℂ)*
      mixedCore low (t*((k:ℝ)/d)/oddCoordinate j) ((r/2)*((k:ℝ)/d)/oddCoordinate j) := by
  cases low
  · unfold cellMode
    have up : oddCoordinate j > 0 := by unfold oddCoordinate; positivity
    have un : (r/2)*((k:ℝ)/d)/oddCoordinate j ≠ 0 :=
      div_ne_zero (mul_ne_zero (by positivity) (div_ne_zero (Int.cast_ne_zero.mpr kp) dp.ne')) up.ne'
    rw [normalizedMode_high_core _ un]
    congr 2
    simp only [factor,longWeight,Bool.false_eq_true,ite_false]
    field_simp [show (P:ℝ) ≠ 0 by exact_mod_cast pp.ne',rp.ne',
      Int.cast_ne_zero.mpr kp,dp.ne',up.ne',Real.pi_ne_zero]
  · simp [cellMode,factor,longWeight,mixedCore]

/-- Both sinc amplitudes are paid with their own frequency envelope.
The determinant and both constants apply to the original correlation. -/
theorem cell_correlation {P V T N : ℕ} {X r K t : ℝ} {k₁ k₂ d₁ d₂ : ℤ}
    (pp : 0 < P) (hV : P ≤ V) (hT : T ≤ 2*P) (np : 0 < N) (xp : 0 < X)
    (rp : 0 < r) (rx : r ≤ X) (K0 : 0 ≤ K) (tl : X/4 ≤ t) (tu : t ≤ X/2)
    (hk₁ : |(k₁:ℝ)| ≤ K) (hk₂ : |(k₂:ℝ)| ≤ K) (nz₁ : k₁ ≠ 0) (nz₂ : k₂ ≠ 0)
    (d₁l : (N:ℝ) ≤ (d₁:ℝ)) (d₂l : (N:ℝ) ≤ (d₂:ℝ))
    (d₁u : (d₁:ℝ) ≤ 2*(N:ℝ)) (d₂u : (d₂:ℝ) ≤ 2*(N:ℝ))
    (hcap : 2*r*K*(N:ℝ) ≤ X/8) (hdet : k₁*d₂-k₂*d₁ ≠ 0) :
    ‖∑ j ∈ Ico V T, cellMode t r k₁ d₁ j * conj (cellMode t r k₂ d₂ j)‖ ≤
      envelope (cutoff P N r) k₁ * envelope (cutoff P N r) k₂ *
        (32*sqrt (X*((k₁.natAbs:ℝ)+(k₂.natAbs:ℝ))/((2*(P:ℝ))*N)) +
          DeterminantCorrelation.inverseCost (2*P) N X / sqrt ((k₁*d₂-k₂*d₁).natAbs:ℝ)) := by
  let U := cutoff P N r
  let low₁ := useAverage U k₁
  let low₂ := useAverage U k₂
  let f₁ := (k₁:ℝ)/d₁
  let f₂ := (k₂:ℝ)/d₂
  let x₁ (j : ℕ) := t*f₁/oddCoordinate j
  let x₂ (j : ℕ) := t*f₂/oddCoordinate j
  let u₁ (j : ℕ) := (r/2)*f₁/oddCoordinate j
  let u₂ (j : ℕ) := (r/2)*f₂/oddCoordinate j
  let w (j : ℕ) := longWeight P j low₁*longWeight P j low₂
  let B := 32*sqrt (X*((k₁.natAbs:ℝ)+(k₂.natAbs:ℝ))/((2*(P:ℝ))*N)) +
          DeterminantCorrelation.inverseCost (2*P) N X / sqrt ((k₁*d₂-k₂*d₁).natAbs:ℝ)
  have a₁ : (0:ℝ) < d₁ := (Nat.cast_pos.mpr np).trans_le d₁l
  have a₂ : (0:ℝ) < d₂ := (Nat.cast_pos.mpr np).trans_le d₂l
  obtain ⟨l0,lmono,lcap⟩ := longWeight_properties pp hT low₁
  obtain ⟨r0,rmono,rcap⟩ := longWeight_properties pp hT low₂
  have w0 (j) : 0 ≤ w j := mul_nonneg (l0 j) (r0 j)
  have wMono : Monotone w := fun _ _ h => mul_le_mul (lmono h) (rmono h) (r0 _) (l0 _)
  have wCap : w (T-1) ≤ 1 := by simpa only [one_mul] using mul_le_mul lcap rcap (r0 _) zero_le_one
  have shifts (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) : |r/2*y| ≤ r/2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ r/2)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨hy.1,hy.2⟩)
  have osc (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) (z : ℝ) (hz : z ∈ Set.Icc (-1:ℝ) 1) :
      ‖∑ j ∈ Ico V T, (w j:ℂ)*phase (x₁ j+u₁ j*y)*phase (-x₂ j+(-u₂ j)*z)‖ ≤ B := by
    have base := shifted_weighted_correlation pp hV hT np xp rp.le rx K0 tl tu (shifts y hy) (shifts z hz)
      hk₁ hk₂ d₁l d₂l d₁u d₂u hcap hdet w w0 wMono wCap
    refine le_of_eq_of_le ?_ base
    congr 1
    apply sum_congr rfl
    intro j _
    rw [mul_assoc,←phase_add,Complex.real_smul]
    congr 2
    unfold x₁ x₂ u₁ u₂ f₁ f₂ shiftedPhase oddCoordinate
    ring
  have un₁ (j : ℕ) (_ : j ∈ Ico V T) : u₁ j ≠ 0 := by
    unfold u₁ f₁ oddCoordinate
    exact div_ne_zero (mul_ne_zero (by positivity) (div_ne_zero (Int.cast_ne_zero.mpr nz₁) a₁.ne')) (by positivity)
  have un₂ (j : ℕ) (_ : j ∈ Ico V T) : -u₂ j ≠ 0 := by
    unfold u₂ f₂ oddCoordinate
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by positivity)
      (div_ne_zero (Int.cast_ne_zero.mpr nz₂) a₂.ne')) (by positivity))
  have normBound := norm_sum_mixed_pair (Ico V T) low₁ low₂ (fun j => (w j:ℂ))
    x₁ u₁ (fun j => -x₂ j) (fun j => -u₂ j) un₁ un₂ osc
  have factored : (∑ j ∈ Ico V T, cellMode t r k₁ d₁ j * conj (cellMode t r k₂ d₂ j)) =
      ((factor P r f₁ low₁*factor P r f₂ low₂:ℝ):ℂ)*
      ∑ j ∈ Ico V T, (w j:ℂ)*mixedCore low₁ (x₁ j) (u₁ j)*mixedCore low₂ (-x₂ j) (-u₂ j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [cellMode_factor j low₁ pp rp nz₁ a₁, cellMode_factor j low₂ pp rp nz₂ a₂,
      map_mul,Complex.conj_ofReal,←mixedCore_neg]
    dsimp only [w,f₁,f₂,x₁,x₂,u₁,u₂]
    push_cast
    ring
  have f₁0 : 0 ≤ factor P r f₁ low₁ := by unfold factor; split <;> positivity
  have f₂0 : 0 ≤ factor P r f₂ low₂ := by unfold factor; split <;> positivity
  have B0 : 0 ≤ B := by unfold B DeterminantCorrelation.inverseCost; positivity
  rw [factored,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg f₁0 f₂0)]
  refine (mul_le_mul_of_nonneg_left normBound (mul_nonneg f₁0 f₂0)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (factor_bound pp np rp nz₁ d₁l d₁u) (factor_bound pp np rp nz₂ d₂l d₂u)
      f₂0 (by unfold envelope; positivity)) B0

#print axioms cell_correlation

end
end OppermannP2.CompleteSincCorrelation
