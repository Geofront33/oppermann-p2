import OppermannP2.Analytic.AdaptivePairD6Normalize
import OppermannP2.Analytic.AdaptivePairAggregation

/-! Real D6 prices for the two directions of a product-bit rectangle. -/

namespace OppermannP2.AdaptivePairD6Prices

open Finset Real BrunBudget
open AdaptivePairD6Rectangle (density coeff fourierWeight)
open LegendreP2.DyadicPrimeMass (Theta4)
open AdaptivePairAxis (lowBit highBit)
open AdaptiveLaneDensity (bin)
open AdaptiveWindow (moduli)

noncomputable section

abbrev height (n : ℕ) : ℝ := sqrt ((n:ℝ)^2+2*n)

abbrev weight (k : ℕ) : ℝ := -AdaptiveWindow.sign k

def diag (a p t : ℕ) : ℝ := binaryPower ((diagonalNumerator p t p a:ℝ)/8)
def pos (a p t : ℕ) : ℝ := binaryPower ((positiveNumerator p t p a:ℝ)/32)
def neg (a p t : ℕ) : ℝ := binaryPower ((negativeNumerator p t p a:ℝ)/32)

def leftDiag (a p t : ℕ) : ℝ := 2.55*0.77*sqrt (density p)*diag a p t
def leftPos (a p t : ℕ) : ℝ := 6.60*0.62*sqrt (density p)*sqrt (density p)*pos a p t
def leftNeg (a p t : ℕ) : ℝ := 27.82*0.71*sqrt (density p)*(density p)^(1/4:ℝ)*neg a p t

def rightDiag (a p t : ℕ) : ℝ := 2.55*0.77*sqrt (density p)*diag a t p
def rightPos (a p t : ℕ) : ℝ := 6.60*0.77*sqrt (density p)*pos a t p
def rightNeg (a p t : ℕ) : ℝ := 27.82*0.77*sqrt (density p)*neg a t p

/-- The smaller prime is the expanded axis. The density input is a
bound for the squared Fourier norm of the product bit. -/
def leftPrice (a p t : ℕ) (u : ℝ) : ℝ :=
  (leftDiag a p t+leftPos a p t+leftNeg a p t)*sqrt u

/-- The product axis is expanded. Its density controls the count. -/
def rightPrice (a p t : ℕ) (u : ℝ) : ℝ :=
  rightDiag a p t*sqrt u + rightPos a p t*u + rightNeg a p t*u^(3/4:ℝ)

def rectPrice (n A : ℕ) (P D : Finset ℕ) : ℝ :=
  |halfTentRectangle n A P D (fun _ => 1) weight|/height n

private theorem height_pos {n : ℕ} (hn : 1999 ≤ n) : 0 < height n := by
  have : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold height
  positivity

private theorem density_nonneg (p : ℕ) : 0 ≤ density p := by unfold density; positivity

private theorem weight_abs (k : ℕ) : |weight k| = 1 := by
  simp only [weight,abs_neg,AdaptiveWindow.abs_sign]

private theorem weight_sq (k : ℕ) : (weight k)^2 = 1 := by
  rw [← sq_abs,weight_abs,one_pow]

private theorem rect_swap (n A : ℕ) (P D : Finset ℕ) :
    halfTentRectangle n A D P weight (fun _ => 1) =
      halfTentRectangle n A P D (fun _ => 1) weight := by
  unfold halfTentRectangle
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun p _ => sum_congr rfl (fun d _ => by rw [mul_comm d p,mul_one,one_mul]))

/-- The normalized real price for the left orientation. -/
theorem left_bound (theta : Theta4) {n A a p t : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (pmin : 47 ≤ p)
    {P D : Finset ℕ} (Pbox : P ⊆ Ico (2^p) (2*2^p)) (Dbox : D ⊆ Ico (2^t) (2*2^t))
    (prime : ∀ x ∈ P, x.Prime) {u : ℝ} (hu : 0 ≤ u)
    (norm : ∀ high : Bool, (∑ x ∈ D, ‖coeff high (2^t) weight x‖^2) ≤ u*((2^t:ℕ):ℝ)) :
    rectPrice n A P D ≤ leftPrice a p t u := by
  have src := AdaptivePairD6Rectangle.prime_expanded theta hn hA pmin P D Pbox Dbox prime weight hu norm
  dsimp only at src
  rw [rect_swap] at src
  let r := density p
  have rp := density_nonneg p
  have raw := AdaptivePairD6Normalize.spatial (p := p) (t := t) score
    (d := 2.55*0.77*sqrt (r*u)) (b := 6.60*0.62*sqrt (r*u)*sqrt r)
    (c := 27.82*0.71*sqrt (r*u)*r^(1/4:ℝ)) (by positivity) (by positivity) (by positivity)
    (show _ ≤ _ from src.trans_eq (by dsimp only [r]; ring))
  unfold rectPrice leftPrice leftDiag leftPos leftNeg diag pos neg
  refine raw.trans_eq ?_
  rw [Real.sqrt_mul (density_nonneg _)]
  dsimp only [r]
  ring

/-- The normalized real price for the right orientation. -/
theorem right_bound (theta : Theta4) {n A a p t : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (pmin : 47 ≤ p)
    {P D : Finset ℕ} (Pbox : P ⊆ Ico (2^p) (2*2^p)) (Dbox : D ⊆ Ico (2^t) (2*2^t))
    (prime : ∀ x ∈ P, x.Prime) {u : ℝ} (hu : 0 ≤ u)
    (count : (D.card:ℝ) ≤ u*((2^t:ℕ):ℝ)) :
    rectPrice n A P D ≤ rightPrice a p t u := by
  have src := AdaptivePairD6Rectangle.product_expanded theta hn hA pmin P D Pbox Dbox prime weight
    (fun d _ => (weight_abs d).le) hu count
  dsimp only at src
  let r := density p
  have rp := density_nonneg p
  have raw := AdaptivePairD6Normalize.spatial (p := t) (t := p) score
    (d := 2.55*0.77*sqrt (u*r)) (b := 6.60*0.77*sqrt (u*r)*sqrt u)
    (c := 27.82*0.77*sqrt (u*r)*u^(1/4:ℝ)) (by positivity) (by positivity) (by positivity)
    (show _ ≤ _ from src.trans_eq (by dsimp only [r]; ring))
  unfold rectPrice rightPrice rightDiag rightPos rightNeg diag pos neg
  refine raw.trans_eq ?_
  rw [Real.sqrt_mul hu]
  have hp : sqrt u * u^(1/4:ℝ) = u^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hu (by norm_num)]
    norm_num
  calc
    _ = 2.55*0.77*sqrt r*diag a t p*sqrt u +
      6.60*0.77*sqrt r*pos a t p*(sqrt u)^2 +
      27.82*0.77*sqrt r*neg a t p*(sqrt u*u^(1/4:ℝ)) := by unfold diag pos neg; ring
    _ = _ := by rw [sq_sqrt hu, hp]; rfl

private theorem plus_one (x : ℝ) : binaryPower (x+1) = 2*binaryPower x := by
  unfold binaryPower
  rw [Real.rpow_add (by norm_num),Real.rpow_one,mul_comm]

private theorem plus_half (x : ℝ) : binaryPower (x+1/2) = √2*binaryPower x := by
  unfold binaryPower
  rw [Real.rpow_add (by norm_num),← Real.sqrt_eq_rpow,mul_comm]

private theorem left_growth (a p t : ℕ) :
    leftDiag a p (t+1) = 2*leftDiag a p t ∧
    leftPos a p (t+1) = √2*leftPos a p t ∧
    leftNeg a p (t+1) = 2*leftNeg a p t := by
  refine ⟨?_,?_,?_⟩
  · unfold leftDiag diag
    rw [show (diagonalNumerator p (t+1) p a:ℝ)/8 =
        (diagonalNumerator p t p a:ℝ)/8+1 by unfold diagonalNumerator; push_cast; ring, plus_one]
    ring
  · unfold leftPos pos
    rw [show (positiveNumerator p (t+1) p a:ℝ)/32 =
        (positiveNumerator p t p a:ℝ)/32+1/2 by unfold positiveNumerator; push_cast; ring, plus_half]
    ring
  · unfold leftNeg neg
    rw [show (negativeNumerator p (t+1) p a:ℝ)/32 =
        (negativeNumerator p t p a:ℝ)/32+1 by unfold negativeNumerator; push_cast; ring, plus_one]
    ring

private theorem right_growth (a p t : ℕ) :
    rightDiag a p (t+1) = √2*rightDiag a p t ∧
    rightPos a p (t+1) = 2*rightPos a p t ∧
    rightNeg a p (t+1) = 2*rightNeg a p t := by
  refine ⟨?_,?_,?_⟩
  · unfold rightDiag diag
    rw [show (diagonalNumerator (t+1) p (t+1) a:ℝ)/8 =
        (diagonalNumerator t p t a:ℝ)/8+1/2 by unfold diagonalNumerator; push_cast; ring, plus_half]
    ring
  · unfold rightPos pos
    rw [show (positiveNumerator (t+1) p (t+1) a:ℝ)/32 =
        (positiveNumerator t p t a:ℝ)/32+1 by unfold positiveNumerator; push_cast; ring, plus_one]
    ring
  · unfold rightNeg neg
    rw [show (negativeNumerator (t+1) p (t+1) a:ℝ)/32 =
        (negativeNumerator t p t a:ℝ)/32+1 by unfold negativeNumerator; push_cast; ring, plus_one]
    ring

private theorem left_nonneg (a p t : ℕ) :
    0 ≤ leftDiag a p t ∧ 0 ≤ leftPos a p t ∧ 0 ≤ leftNeg a p t := by
  have := density_nonneg p
  unfold leftDiag leftPos leftNeg diag pos neg binaryPower
  exact ⟨by positivity, by positivity, by positivity⟩

private theorem right_nonneg (a p t : ℕ) :
    0 ≤ rightDiag a p t ∧ 0 ≤ rightPos a p t ∧ 0 ≤ rightNeg a p t := by
  have := density_nonneg p
  unfold rightDiag rightPos rightNeg diag pos neg binaryPower
  exact ⟨by positivity, by positivity, by positivity⟩

theorem leftPrice_nonneg (a p t : ℕ) (u : ℝ) : 0 ≤ leftPrice a p t u := by
  obtain ⟨hd,hp,hn⟩ := left_nonneg a p t
  unfold leftPrice
  positivity

theorem rightPrice_nonneg (a p t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ rightPrice a p t u := by
  obtain ⟨hd,hp,hn⟩ := right_nonneg a p t
  unfold rightPrice
  positivity

/-- The low and high product bits use the same left orientation and
the shared weighted occupancy. -/
theorem joint_left (a p t : ℕ) {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (occupied : x+2*y ≤ 0.75*u) :
    leftPrice a p t x + leftPrice a p (t+1) y ≤
      (18/25:ℝ)*0.867*(leftPrice a p t u + leftPrice a p (t+1) (u/2)) := by
  obtain ⟨hd,hp,hn⟩ := left_nonneg a p t
  obtain ⟨dg,pg,ng⟩ := left_growth a p t
  have raw := PairOccupancy.prime_axis_expanded hx hy occupied hd hp hn
  unfold leftPrice
  rw [dg,pg,ng]
  have b := AdaptivePairAggregation.location_factor_upper
  have h₁ : sqrt (0.75*u) = sqrt (0.75:ℝ)*sqrt u := Real.sqrt_mul (by norm_num) _
  have h₂ : sqrt (0.75*u/2) = sqrt (0.75:ℝ)*sqrt (u/2) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num : 0 ≤ (0.75:ℝ))]
  rw [h₁,h₂] at raw
  have main0 : 0 ≤ (leftDiag a p t+leftPos a p t+leftNeg a p t)*√u := by positivity
  have main1 : 0 ≤ (2*leftDiag a p t+√2*leftPos a p t+2*leftNeg a p t)*√(u/2) := by positivity
  refine raw.trans ?_
  calc
    _ = (18/25:ℝ)*√(0.75:ℝ)*
        ((leftDiag a p t+leftPos a p t+leftNeg a p t)*√u +
          (2*leftDiag a p t+√2*leftPos a p t+2*leftNeg a p t)*√(u/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b (by norm_num)) (add_nonneg main0 main1)

/-- The low and high product bits share a common count and use the
same right orientation. -/
theorem joint_right (a p t : ℕ) {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (occupied : x+2*y ≤ u) :
    rightPrice a p t x + rightPrice a p (t+1) y ≤
      (18/25:ℝ)*(rightPrice a p t u + rightPrice a p (t+1) (u/2)) := by
  obtain ⟨hd,hp,hn⟩ := right_nonneg a p t
  obtain ⟨dg,pg,ng⟩ := right_growth a p t
  unfold rightPrice
  rw [dg,pg,ng]
  exact PairOccupancy.product_axis_expanded hx hy occupied hd hp hn

open AdaptivePairAggregation (decay half_density_decay)

private theorem sqrt_mul_decay : decay*√(2:ℝ) = 1 := by
  unfold decay
  exact inv_mul_cancel₀ (sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)).ne'

private theorem two_mul_decay : 1 ≤ decay*2 := by
  calc
    _ = decay*√(2:ℝ) := sqrt_mul_decay.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_trans (le_of_lt sqrt_two_lt_three_halves) (by norm_num)) AdaptivePairAggregation.decay_nonneg

theorem left_step (a p t : ℕ) (u : ℝ) :
    leftPrice a p t u ≤ decay*leftPrice a p (t+1) u := by
  obtain ⟨hg₀,hg₁,hg₂⟩ := left_growth a p t
  obtain ⟨hd,hp,hn⟩ := left_nonneg a p t
  unfold leftPrice
  rw [hg₀,hg₁,hg₂]
  have h₀ := le_mul_of_one_le_right hd two_mul_decay
  have h₂ := le_mul_of_one_le_right hn two_mul_decay
  rw [show decay*((2*leftDiag a p t+√2*leftPos a p t+2*leftNeg a p t)*√u) =
      (leftDiag a p t*(decay*2)+leftPos a p t*(decay*√2)+leftNeg a p t*(decay*2))*√u by ring,
    sqrt_mul_decay,mul_one]
  exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add h₀ le_rfl) h₂) (sqrt_nonneg _)

theorem right_step (a p t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    rightPrice a p t u ≤ decay*rightPrice a p (t+1) u := by
  obtain ⟨hg₀,hg₁,hg₂⟩ := right_growth a p t
  obtain ⟨hd,hp,hn⟩ := right_nonneg a p t
  unfold rightPrice
  rw [hg₀,hg₁,hg₂]
  have h₁ := le_mul_of_one_le_right hp two_mul_decay
  have h₂ := le_mul_of_one_le_right hn two_mul_decay
  rw [show decay*(√2*rightDiag a p t*√u+2*rightPos a p t*u+2*rightNeg a p t*u^(3/4:ℝ)) =
      (decay*√2)*rightDiag a p t*√u+(rightPos a p t*(decay*2))*u+
        (rightNeg a p t*(decay*2))*u^(3/4:ℝ) by ring,
    sqrt_mul_decay,one_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hu))
    (mul_le_mul_of_nonneg_right h₂ (rpow_nonneg hu _))

theorem left_half (a p t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    leftPrice a p t (u/2) ≤ decay*leftPrice a p t u := by
  obtain ⟨hd,hp,hn⟩ := left_nonneg a p t
  unfold leftPrice
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,mul_left_comm decay]
  exact mul_le_mul_of_nonneg_left (half_density_decay hu le_rfl) (by positivity)

theorem right_half (a p t : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    rightPrice a p t (u/2) ≤ decay*rightPrice a p t u := by
  obtain ⟨hd,hp,hn⟩ := right_nonneg a p t
  have h₁ := half_density_decay hu (show (1/2:ℝ) ≤ 1 by norm_num)
  simp only [rpow_one] at h₁
  have h₀ := half_density_decay hu (show (1/2:ℝ) ≤ 1/2 from le_rfl)
  simp only [← sqrt_eq_rpow] at h₀
  have h₂ := half_density_decay hu (show (1/2:ℝ) ≤ 3/4 by norm_num)
  unfold rightPrice
  calc
    _ ≤ rightDiag a p t*(decay*√u)+rightPos a p t*(decay*u)+rightNeg a p t*(decay*u^(3/4:ℝ)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ hd) (mul_le_mul_of_nonneg_left h₁ hp))
        (mul_le_mul_of_nonneg_left h₂ hn)
    _ = _ := by ring

/-- Each product bit can choose its D6 orientation independently
when bounded with its separate maximal occupancy. -/
def separatePrice (a p t : ℕ) (u : ℝ) : ℝ :=
  min (leftPrice a p t u) (rightPrice a p t u) +
    min (leftPrice a p (t+1) (u/2)) (rightPrice a p (t+1) (u/2))

def jointLeftPrice (a p t : ℕ) (u : ℝ) : ℝ :=
  (18/25:ℝ)*0.867*(leftPrice a p t u + leftPrice a p (t+1) (u/2))

def jointRightPrice (a p t : ℕ) (u : ℝ) : ℝ :=
  (18/25:ℝ)*(rightPrice a p t u + rightPrice a p (t+1) (u/2))

def selectedPrice (a p t : ℕ) (u : ℝ) : ℝ :=
  min (separatePrice a p t u) (min (jointLeftPrice a p t u) (jointRightPrice a p t u))

private def envelopeDensity (D : Finset ℕ) (t : ℕ) : ℝ :=
  (∑ x ∈ D, AdaptivePairLocation.weight ((x:ℝ)/(2:ℝ)^t))/(2:ℝ)^t

private theorem envelopeDensity_nonneg (D : Finset ℕ) (t : ℕ) :
    0 ≤ envelopeDensity D t := by
  unfold envelopeDensity
  exact div_nonneg (sum_nonneg fun _ _ => AdaptivePairLocation.weight_nonneg _) (by positivity)

private theorem cast_two_pow (t : ℕ) : ((2^t:ℕ):ℝ) = (2:ℝ)^t := by simp

private theorem envelope_norm (D : Finset ℕ) (t : ℕ) (high : Bool) :
    (∑ x ∈ D, ‖coeff high (2^t) weight x‖^2) ≤ envelopeDensity D t*((2^t:ℕ):ℝ) := by
  unfold envelopeDensity
  rw [cast_two_pow, div_mul_cancel₀ _ (by positivity)]
  apply sum_le_sum
  intro x _
  rw [AdaptivePairD6Rectangle.coeff_norm_sq,weight_sq,mul_one,cast_two_pow]
  cases high
  · simp only [fourierWeight,Bool.false_eq_true,ite_false,AdaptivePairLocation.weight,one_div_div]
    exact le_max_left _ _
  · simp only [fourierWeight,ite_true,AdaptivePairLocation.weight,div_div,mul_comm (2:ℝ)]
    exact le_max_right _ _

private theorem count_norm {D : Finset ℕ} {t : ℕ} (box : D ⊆ Ico (2^t) (2*2^t)) (high : Bool) :
    (∑ x ∈ D, ‖coeff high (2^t) weight x‖^2) ≤ D.card := by
  calc
    _ ≤ ∑ x ∈ D, (1:ℝ) := by
      apply sum_le_sum
      intro x hx
      have h := AdaptivePairD6Rectangle.abs_coeff_le_one (b := high)
        (by positivity : 0 < (2:ℕ)^t) (box hx) (weight_abs x).le
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by simp

private def countDensity (D : Finset ℕ) (t : ℕ) : ℝ := (D.card:ℝ)/(2:ℝ)^t

private theorem countDensity_nonneg (D : Finset ℕ) (t : ℕ) :
    0 ≤ countDensity D t := by unfold countDensity; positivity

private theorem countDensity_mul (D : Finset ℕ) (t : ℕ) :
    countDensity D t*((2^t:ℕ):ℝ) = (D.card:ℝ) := by
  unfold countDensity
  rw [cast_two_pow,div_mul_cancel₀ _ (by positivity)]

/-- All three real prices for one actual modulus bin. Joint left
uses squared weights for both Fourier signs simultaneously. -/
theorem bin_bounds (theta : Theta4) {n A a p q r : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (pmin : 47 ≤ p) (qmin : 47 ≤ q) {P Q : Finset ℕ}
    (Pbox : P ⊆ Ico (2^p) (2*2^p)) (Qbox : Q ⊆ Ico (2^q) (2*2^q))
    (Pprime : ∀ x ∈ P, x.Prime) (Qprime : ∀ x ∈ Q, x.Prime)
    {support : Finset (Finset ℕ)} (positive : ∀ d ∈ moduli support, 0 < d)
    {eta : ℝ} (card : ((bin support r).card:ℝ) ≤ eta*(2:ℝ)^r) :
    let cost := |AdaptivePairAggregation.binRectangle n A P Q support q r|/height n
    let u := density q * eta
    cost ≤ separatePrice a p (q+r) u ∧
      cost ≤ jointLeftPrice a p (q+r) u ∧ cost ≤ jointRightPrice a p (q+r) u := by
  intro cost u
  let t := q+r
  let D₀ := lowBit Q (bin support r) t
  let D₁ := highBit Q (bin support r) t
  obtain ⟨box₀,box₁⟩ := AdaptivePairAggregation.bin_boxes (r := r) Qbox positive
  have cardJoint : countDensity D₀ t + 2*countDensity D₁ (t+1) ≤ u := by
    have raw := AdaptivePairAggregation.bin_unweighted_occupancy (r := r) theta (by omega : 40 ≤ q)
      Qbox Qprime card
    simpa only [t,D₀,D₁,countDensity,u,density,mul_div_assoc] using raw
  have envelopeJoint : envelopeDensity D₀ t + 2*envelopeDensity D₁ (t+1) ≤ 0.75*u := by
    have raw := AdaptivePairAggregation.bin_occupancy (r := r) theta qmin Qbox Qprime positive card
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    simpa only [t,D₀,D₁,envelopeDensity,u,density,mul_div_assoc,mul_assoc] using raw
  have x₀ := countDensity_nonneg D₀ t
  have x₁ := countDensity_nonneg D₁ (t+1)
  have u₀ : countDensity D₀ t ≤ u := by linarith only [cardJoint,x₁]
  have u₁ : countDensity D₁ (t+1) ≤ u/2 := by linarith only [cardJoint,x₀]
  have un := x₀.trans u₀
  have un' : 0 ≤ u/2 := by positivity
  have lo_count : (D₀.card:ℝ) ≤ u*((2^t:ℕ):ℝ) := by
    rw [← countDensity_mul D₀ t]
    exact mul_le_mul_of_nonneg_right u₀ (by positivity)
  have hi_count : (D₁.card:ℝ) ≤ (u/2)*((2^(t+1):ℕ):ℝ) := by
    rw [← countDensity_mul D₁ (t+1)]
    exact mul_le_mul_of_nonneg_right u₁ (by positivity)
  have tri : cost ≤ rectPrice n A P D₀ + rectPrice n A P D₁ := by
    dsimp [cost,AdaptivePairAggregation.binRectangle,rectPrice,D₀,D₁,t]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (height_pos hn).le
  refine ⟨?_,?_,?_⟩
  · exact tri.trans (add_le_add
      (le_min
        (left_bound theta hn hA score pmin Pbox box₀ Pprime un (fun m => (count_norm box₀ m).trans lo_count))
        (right_bound theta hn hA score pmin Pbox box₀ Pprime un lo_count))
      (le_min
        (left_bound theta hn hA score pmin Pbox box₁ Pprime un' (fun m => (count_norm box₁ m).trans hi_count))
        (right_bound theta hn hA score pmin Pbox box₁ Pprime un' hi_count)))
  · have y₀ := envelopeDensity_nonneg D₀ t
    have y₁ := envelopeDensity_nonneg D₁ (t+1)
    exact tri.trans ((add_le_add
      (left_bound theta hn hA score pmin Pbox box₀ Pprime y₀ (envelope_norm D₀ t))
      (left_bound theta hn hA score pmin Pbox box₁ Pprime y₁ (envelope_norm D₁ (t+1)))).trans
      (joint_left a p t y₀ y₁ envelopeJoint))
  · exact tri.trans ((add_le_add
      (right_bound theta hn hA score pmin Pbox box₀ Pprime x₀ (countDensity_mul D₀ t).ge)
      (right_bound theta hn hA score pmin Pbox box₁ Pprime x₁ (countDensity_mul D₁ (t+1)).ge)).trans
      (joint_right a p t x₀ x₁ cardJoint))

/-- Pricing the actual bin with the minimum of the three available
real direction choices maintains a rigorous upper bound. -/
theorem selected_bound (theta : Theta4) {n A a p q r : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (pmin : 47 ≤ p) (qmin : 47 ≤ q) {P Q : Finset ℕ}
    (Pbox : P ⊆ Ico (2^p) (2*2^p)) (Qbox : Q ⊆ Ico (2^q) (2*2^q))
    (Pprime : ∀ x ∈ P, x.Prime) (Qprime : ∀ x ∈ Q, x.Prime)
    {support : Finset (Finset ℕ)} (positive : ∀ d ∈ moduli support, 0 < d)
    {eta : ℝ} (card : ((bin support r).card:ℝ) ≤ eta*(2:ℝ)^r) :
    |AdaptivePairAggregation.binRectangle n A P Q support q r|/height n ≤
      selectedPrice a p (q+r) (density q * eta) := by
  obtain ⟨sep,left,right⟩ := bin_bounds theta hn hA score pmin qmin Pbox Qbox Pprime Qprime positive card
  exact le_min sep (le_min left right)

end

end OppermannP2.AdaptivePairD6Prices
