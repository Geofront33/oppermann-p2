import OppermannP2.Analytic.AdaptivePairReciprocal
import OppermannP2.Analytic.AdaptivePairFourier

/-! Round the three location refinements for a D6 rectangle before
integrating the half-tent modes. -/

namespace OppermannP2.AdaptivePairD6Factors

open Real Finset LegendreP2.Bilinear
open AdaptivePairReciprocal (positiveCoeff negativeCoeff)
open LegendreP2.TruncatedDifference (sqrt_sqrt_quarter)

noncomputable section

theorem diagonal {rho tau : ℝ} (hr : 0 ≤ rho) (ht : 0 ≤ tau) :
    sqrt ((0.59*rho)*tau) ≤ 0.77*sqrt (rho*tau) := by
  apply (sqrt_le_left (by positivity)).2
  rw [mul_pow,sq_sqrt (mul_nonneg hr ht)]
  nlinarith only [mul_nonneg hr ht]

theorem positive {rho tau : ℝ} (hr : 0 ≤ rho) (ht : 0 ≤ tau) :
    sqrt ((0.377*rho)*tau) ≤ 0.62*sqrt (rho*tau) := by
  apply (sqrt_le_left (by positivity)).2
  rw [mul_pow,sq_sqrt (mul_nonneg hr ht)]
  nlinarith only [mul_nonneg hr ht]

theorem negative {rho tau : ℝ} (hr : 0 ≤ rho) (ht : 0 ≤ tau) :
    sqrt ((0.470*rho)*tau)*WeightedD6Mode.penalty ≤ 0.71*sqrt (rho*tau) := by
  have two : sqrt (2:ℝ) ≤ 283/200 :=
    (sqrt_le_left (by norm_num)).2 (by norm_num)
  have factor : 0.470*((3/4:ℝ)*sqrt 2) ≤ (0.71:ℝ)^2 := by
    linarith only [two]
  unfold WeightedD6Mode.penalty
  rw [← sqrt_mul (by positivity)]
  apply (sqrt_le_left (by positivity)).2
  rw [mul_pow,sq_sqrt (mul_nonneg hr ht)]
  have paid := mul_le_mul_of_nonneg_right factor (mul_nonneg hr ht)
  convert paid using 1 <;> ring

/-- Prime-axis expansion gives three distinct constants for the moments. -/
theorem prime_mode {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2*T)) (bsub : B ⊆ Ico P (2*P)) (a b : ℕ → ℂ)
    {t ρ τ : ℝ} (ht : t ≠ 0) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (pop : (B.card:ℝ) ≤ ρ*P) (am : (∑ m ∈ A, ‖a m‖^2) ≤ τ*T)
    (bd : (∑ u ∈ B, ‖b u‖^2) ≤ (0.59*ρ)*P)
    (bp : (∑ u ∈ B, (positiveCoeff P b u)^2) ≤ (0.377*ρ)*P)
    (bn : (∑ u ∈ B, (negativeCoeff P b u)^2) ≤ (0.470*ρ)*P) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ≤
      (0.77*sqrt (ρ*τ))*((P:ℝ)*T/sqrt P) +
      (0.62*sqrt (ρ*τ))*(2*sqrt ρ*P*sqrt T*sqrt (sqrt F)) +
      (0.71*sqrt (ρ*τ))*(sqrt (512/9:ℝ)*ρ^(1/4:ℝ)*P*T/sqrt (sqrt F)) := by
  intro F
  refine (AdaptivePairReciprocal.frequency hT hP A B asub bsub a b ht hρ hτ
    (by positivity) (by positivity) (by positivity) pop am bd bp bn).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (diagonal hρ hτ) (by positivity))
    (mul_le_mul_of_nonneg_right (positive hρ hτ) (by positivity)))
    (mul_le_mul_of_nonneg_right (negative hρ hτ) (by positivity))

/-- When the product axis is expanded, the prime-axis norm lies entirely
on the Cauchy–Schwarz side. -/
theorem product_mode {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2*T)) (bsub : B ⊆ Ico P (2*P)) (a b : ℕ → ℂ)
    {t ρ τ : ℝ} (ht : t ≠ 0) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (bb : ∀ u ∈ B, ‖b u‖ ≤ 1)
    (pop : (B.card:ℝ) ≤ ρ*P) (am : (∑ m ∈ A, ‖a m‖^2) ≤ (0.59*τ)*T) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ≤
      (0.77*sqrt (ρ*τ))*((P:ℝ)*T/sqrt P +
        2*sqrt ρ*P*sqrt T*sqrt (sqrt F) +
        sqrt (512/9:ℝ)*ρ^(1/4:ℝ)*P*T/sqrt (sqrt F)) := by
  intro F
  have leq := dyadic_reciprocal_rectangle_bound_of_norm hT hP A B asub bsub a b bb
    ht hρ (by positivity : 0 ≤ 0.59*τ) am pop
  change _ ≤ sqrt (ρ*(0.59*τ))*((P:ℝ)*T/sqrt P +
      2*sqrt ρ*P*sqrt T*F^(1/4:ℝ) + sqrt (512/9:ℝ)*ρ^(1/4:ℝ)*P*T/F^(1/4:ℝ)) at leq
  rw [← sqrt_sqrt_quarter (by dsimp [F]; positivity),
    show ρ*(0.59*τ) = (0.59*ρ)*τ by ring] at leq
  exact leq.trans (mul_le_mul_of_nonneg_right (diagonal hρ hτ) (by positivity))

end

end OppermannP2.AdaptivePairD6Factors
