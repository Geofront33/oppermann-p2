import OppermannP2.Analytic.AdaptivePairSpatialWord
import OppermannP2.Analytic.AdaptivePairD6AggregatePrice

/-! Outward fixed-point rounding of the real D6 direction prices. -/

namespace OppermannP2.AdaptivePairD6Round

open Real BrunBudget
open AdaptivePairD6Rectangle (density)
open AdaptivePairD6Prices
open AdaptivePairD6Words (primeWord leftWord rightWord)
open AdaptivePairSpatialWord (height)

private theorem nv (w : ℕ) : 0 ≤ value w := by unfold value; positivity

theorem density_le {p : ℕ} (h : 0 < p) : density p ≤ value (primeWord p) := by
  unfold density primeWord
  have eq : 1.001/(0.69*(p:ℝ)) = (1001:ℝ)/((690*p:ℕ):ℝ) := by push_cast; ring
  rw [eq]
  exact fractionWord_sound 1001 (690*p) (by omega)

private theorem nonneg (p : ℕ) : 0 ≤ density p := by unfold density; positivity

theorem left_price_at {a p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u) {v : ℕ}
    (upper : u ≤ value v) : leftPrice a p t u ≤ value (leftWord p t a (primeWord p) v) := by
  let rho := density p
  let r := value (primeWord p)
  have rlo : rho ≤ r := density_le hp
  have p0 : 0 ≤ rho := nonneg p
  have rv : 0 ≤ r := nv _
  have uv : 0 ≤ value v := nv _
  have a0 := (binaryPower_pos ((diagonalNumerator p t p a:ℝ)/8)).le
  have a1 := (binaryPower_pos ((positiveNumerator p t p a:ℝ)/32)).le
  have a2 := (binaryPower_pos ((negativeNumerator p t p a:ℝ)/32)).le
  calc
    _ = sqrt (rho*u)*(
        0.77*2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
        0.62*6.60*sqrt rho*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
        0.71*27.82*rho^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32)) := by
      unfold leftPrice leftDiag leftPos leftNeg diag pos neg
      rw [sqrt_mul p0]
      dsimp only [rho]
      ring
    _ ≤ sqrt (r*value v)*(
        0.77*2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
        0.62*6.60*sqrt r*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
        0.71*27.82*r^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32)) := by
      gcongr
    _ ≤ _ := AdaptivePairD6Words.left_sound p t a (primeWord p) v

theorem right_price_at {a p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u) {v : ℕ}
    (upper : u ≤ value v) : rightPrice a p t u ≤ value (rightWord t p a v (primeWord p)) := by
  let rho := density p
  let r := value (primeWord p)
  have rlo : rho ≤ r := density_le hp
  have p0 : 0 ≤ rho := nonneg p
  have rv : 0 ≤ r := nv _
  have uv : 0 ≤ value v := nv _
  have a0 := (binaryPower_pos ((diagonalNumerator t p t a:ℝ)/8)).le
  have a1 := (binaryPower_pos ((positiveNumerator t p t a:ℝ)/32)).le
  have a2 := (binaryPower_pos ((negativeNumerator t p t a:ℝ)/32)).le
  have quart (x : ℝ) (h : 0 ≤ x) : sqrt x * x^(1/4:ℝ) = x^(3/4:ℝ) := by
    rw [sqrt_eq_rpow,← rpow_add' h (by norm_num)]
    norm_num
  calc
    _ = 0.77*sqrt (u*rho)*(
      2.55*binaryPower ((diagonalNumerator t p t a:ℝ)/8) +
      6.60*sqrt u*binaryPower ((positiveNumerator t p t a:ℝ)/32) +
      27.82*u^(1/4:ℝ)*binaryPower ((negativeNumerator t p t a:ℝ)/32)) := by
      unfold rightPrice rightDiag rightPos rightNeg diag pos neg
      rw [sqrt_mul hu]
      calc
        _ = 2.55*0.77*sqrt rho*diag a t p*sqrt u +
          6.60*0.77*sqrt rho*pos a t p*(sqrt u)^2 +
          27.82*0.77*sqrt rho*neg a t p*(sqrt u*u^(1/4:ℝ)) := by
          rw [sq_sqrt hu, quart u hu]
          rfl
        _ = _ := by unfold diag pos neg; ring
    _ ≤ 0.77*sqrt (value v*r)*(
      2.55*binaryPower ((diagonalNumerator t p t a:ℝ)/8) +
      6.60*sqrt (value v)*binaryPower ((positiveNumerator t p t a:ℝ)/32) +
      27.82*(value v)^(1/4:ℝ)*binaryPower ((negativeNumerator t p t a:ℝ)/32)) := by
      gcongr
    _ ≤ _ := AdaptivePairD6Words.right_sound t p a v (primeWord p)

theorem left_price {p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u) {v : ℕ}
    (upper : u ≤ value v) : leftPrice height p t u ≤ value (leftWord p t height (primeWord p) v) :=
  left_price_at hp hu upper

theorem right_price {p t : ℕ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u) {v : ℕ}
    (upper : u ≤ value v) : rightPrice height p t u ≤ value (rightWord t p height v (primeWord p)) :=
  right_price_at hp hu upper

end OppermannP2.AdaptivePairD6Round
