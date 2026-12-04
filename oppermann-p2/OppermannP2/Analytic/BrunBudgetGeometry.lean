import OppermannP2.Analytic.BrunFourier

/-! Geometry and quarter-score exponents for the D7 rectangle budget. -/

namespace OppermannP2.BrunBudget

open Finset BrunFourier BrunRectangle BrunLag
open scoped BigOperators

noncomputable section

/-- A real power of two, including negative exponents. -/
def binaryPower (x : ℝ) : ℝ := (2:ℝ)^x

theorem binaryPower_pos (x : ℝ) : 0 < binaryPower x := by unfold binaryPower; positivity

private theorem binaryPower_add (x y : ℝ) : binaryPower (x+y) = binaryPower x*binaryPower y :=
  Real.rpow_add (by norm_num) x y

private theorem binaryPower_sub (x y : ℝ) : binaryPower (x-y) = binaryPower x/binaryPower y :=
  Real.rpow_sub (by norm_num) x y

private theorem binaryPower_natPow (x : ℝ) (m : ℕ) :
    (binaryPower x)^m = binaryPower (x*m) := by
  unfold binaryPower
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]

private theorem binaryPower_sqrt (x : ℝ) :
    Real.sqrt (binaryPower x) = binaryPower (x/2) := by
  unfold binaryPower
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

private theorem binaryPower_nat (m : ℕ) : ((2^m:ℕ):ℝ) = binaryPower m := by
  simp [binaryPower,Real.rpow_natCast]

/-- Quarter-score numerators in the convention of `truncated_rectangle.hpp`.
Their denominators are 8, 32, and 32 respectively. -/
def diagonalNumerator (p t j a : ℕ) : ℤ := 8*((p:ℤ)+t)-4*j-a

def positiveNumerator (p t j a : ℕ) : ℤ := 32*((p:ℤ)+t)-16*t+8*j-8*p-3*a

def negativeNumerator (p t j a : ℕ) : ℤ := 32*((p:ℤ)+t)+8*p-8*j-5*a

/-- The archived implementation splits the quarter-score into the height
`h` and remainder `q`. These are the exact three signed numerators
passed to its power routine. -/
theorem archive_numerator_formulas (p t j h q : ℕ) :
    let e := (p:ℤ)+t
    diagonalNumerator p t j (4*h+q) = 4*(2*e-j-h)-q ∧
    positiveNumerator p t j (4*h+q) = 4*(8*e-4*t+2*j-2*p-3*h)-3*q ∧
    negativeNumerator p t j (4*h+q) = 4*(8*e+2*p-2*j-5*h)-5*q := by
  intro e
  dsimp [e,diagonalNumerator,positiveNumerator,negativeNumerator]
  push_cast
  exact ⟨by ring,by ring,by ring⟩

/-- The square-root length factor of the truncated short axis. -/
def lengthFactor (p j : ℕ) : ℝ := Real.sqrt (1+binaryPower ((j:ℝ)-p))

/-- The three (unrounded) contributions in units of `√(Xρτ)`. -/
def diagonalPart (p t j a : ℕ) : ℝ :=
  (2.55:ℝ)*binaryPower ((diagonalNumerator p t j a:ℝ)/8)

def positivePart (p t j a : ℕ) (α : ℝ) : ℝ :=
  (9.72:ℝ)*Real.sqrt α*binaryPower ((positiveNumerator p t j a:ℝ)/32)

def negativePart (p t j a : ℕ) (β : ℝ) : ℝ :=
  (26.20:ℝ)*Real.sqrt β*binaryPower ((negativeNumerator p t j a:ℝ)/32)

private theorem score_to_sqrt (n a : ℕ) (score : (2:ℕ)^a ≤ (n^2+2*n)^4) :
    binaryPower ((a:ℝ)/8) ≤ Real.sqrt ((n:ℝ)^2+2*n) := by
  have sc : (2:ℝ)^a ≤ ((n:ℝ)^2+2*n)^4 := by exact_mod_cast score
  have h := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(2:ℝ)^a) sc (by norm_num : (0:ℝ)≤1/8)
  rw [← Real.rpow_natCast (2:ℝ) a,
    ← Real.rpow_natCast ((n:ℝ)^2+2*n) 4,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_mul (by positivity : (0:ℝ)≤(n:ℝ)^2+2*n)] at h
  norm_num at h
  rw [Real.sqrt_eq_rpow]
  simpa [binaryPower, div_eq_mul_inv] using h

private theorem diagonal_geometry (p t j a : ℕ) :
    (2.55:ℝ)^2 * ((((2^t:ℕ):ℝ)*((2^p:ℕ):ℝ))^2/((2^j:ℕ):ℝ)) /
        binaryPower ((a:ℝ)/8)^2 = diagonalPart p t j a ^ 2 := by
  have mono :
      ((((2^t:ℕ):ℝ)*((2^p:ℕ):ℝ))^2/((2^j:ℕ):ℝ)) /
        binaryPower ((a:ℝ)/8)^2 = (binaryPower ((diagonalNumerator p t j a:ℝ)/8))^2 := by
    simp only [binaryPower_nat, binaryPower_natPow, ← binaryPower_add, ← binaryPower_sub]
    unfold diagonalNumerator
    congr 1
    push_cast
    ring
  unfold diagonalPart
  simp only [mul_pow] at mono ⊢
  rw [← mono]
  ring

private theorem positive_geometry (p t j a : ℕ) (α : ℝ) (ha : 0 ≤ α) :
    (9.72:ℝ)^2 * (α*((2^t:ℕ):ℝ)*((2^p:ℕ):ℝ)^2 *
      Real.sqrt (((2^j:ℕ):ℝ)/((2^p:ℕ):ℝ))) /
        (binaryPower ((a:ℝ)/8)*Real.sqrt (binaryPower ((a:ℝ)/8))) =
      positivePart p t j a α ^ 2 := by
  have monomial :
      (((2^t:ℕ):ℝ)*((2^p:ℕ):ℝ)^2*Real.sqrt (((2^j:ℕ):ℝ)/((2^p:ℕ):ℝ))) /
        (binaryPower ((a:ℝ)/8)*Real.sqrt (binaryPower ((a:ℝ)/8))) =
      (binaryPower ((positiveNumerator p t j a:ℝ)/32))^2 := by
    simp only [binaryPower_nat, binaryPower_natPow, ← binaryPower_add, ← binaryPower_sub, binaryPower_sqrt]
    unfold positiveNumerator
    congr 1
    push_cast
    ring
  unfold positivePart
  rw [mul_pow,mul_pow,Real.sq_sqrt ha, ← monomial]
  ring

private theorem negative_geometry (p t j a : ℕ) (β : ℝ) (hb : 0 ≤ β) :
    (26.20:ℝ)^2 * (β*(((2^t:ℕ):ℝ)*((2^p:ℕ):ℝ))^2 *
      Real.sqrt (((2^p:ℕ):ℝ)/((2^j:ℕ):ℝ))) /
        (binaryPower ((a:ℝ)/8)^2*Real.sqrt (binaryPower ((a:ℝ)/8))) =
      negativePart p t j a β ^ 2 := by
  have monomial :
      ((((2^t:ℕ):ℝ)*((2^p:ℕ):ℝ))^2*Real.sqrt (((2^p:ℕ):ℝ)/((2^j:ℕ):ℝ))) /
        (binaryPower ((a:ℝ)/8)^2*Real.sqrt (binaryPower ((a:ℝ)/8))) =
      (binaryPower ((negativeNumerator p t j a:ℝ)/32))^2 := by
    simp only [binaryPower_nat, binaryPower_natPow, ← binaryPower_add, ← binaryPower_sub, binaryPower_sqrt]
    unfold negativeNumerator
    congr 1
    push_cast
    ring
  unfold negativePart
  simp only [mul_pow] at monomial
  simp only [mul_pow,Real.sq_sqrt hb]
  rw [← monomial]
  ring

/-- Actual half-tent geometry at a lower quarter-score. The three exponents
are the exact archived integer formulas, before outward rounding. -/
theorem halfTent_D7_quarter_score {n A p t j a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mcount : (M.card:ℝ) ≤ τ*((2^t:ℕ):ℝ)) (bcount : (B.card:ℝ) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ)) :
    let X := (n:ℝ)^2+2*n
    |halfTentRectangle n A M B w c|/Real.sqrt X ≤
      Real.sqrt (ρ*τ) * (lengthFactor p j *
        Real.sqrt (diagonalPart p t j a ^ 2 + positivePart p t j a α ^ 2 + negativePart p t j a β ^ 2)) := by
  intro X
  let S := Real.sqrt X
  let L := binaryPower ((a:ℝ)/8)
  let T := (2^t:ℕ)
  let P := (2^p:ℕ)
  let R := (2^j:ℕ)
  have Lp : 0 < L := binaryPower_pos _
  have LS : L ≤ S := score_to_sqrt n a score
  have Snon := Lp.le.trans LS
  have bound := halfTent_rectangle_D7_normalized hn hA (T:=T) (P:=P) (R:=R)
    (by dsimp [T]; positivity) (by dsimp [R]; positivity)
    (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj) M B w c mbox bbox mw bc hρ hτ hα hβ
    mcount bcount hpos hneg
  change |halfTentRectangle n A M B w c|/S ≤
    Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
      Real.sqrt ((2.55:ℝ)^2*(((T:ℝ)*P)^2/R)/S^2 +
        (9.72:ℝ)^2*(α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P))/(S*Real.sqrt S) +
        (26.20:ℝ)^2*(β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R))/(S^2*Real.sqrt S)) at bound
  have root := Real.sqrt_le_sqrt LS
  have square := pow_le_pow_left₀ Lp.le LS 2
  have d0 := div_le_div_of_nonneg_left
    (show 0 ≤ (2.55:ℝ)^2*(((T:ℝ)*P)^2/R) by positivity) (by positivity) square
  have d1 := div_le_div_of_nonneg_left
    (show 0 ≤ (9.72:ℝ)^2*(α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P)) by positivity) (by positivity)
    (mul_le_mul LS root (Real.sqrt_nonneg _) Snon)
  have d2 := div_le_div_of_nonneg_left
    (show 0 ≤ (26.20:ℝ)^2*(β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R)) by positivity) (by positivity)
    (mul_le_mul square root (Real.sqrt_nonneg _) (sq_nonneg _))
  rw [diagonal_geometry p t j a] at d0
  rw [positive_geometry p t j a α hα] at d1
  rw [negative_geometry p t j a β hβ] at d2
  refine bound.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add (add_le_add d0 d1) d2))
    (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (mul_nonneg hρ hτ), mul_assoc]
  have ratio : (R:ℝ)/P = binaryPower ((j:ℝ)-p) := by
    dsimp [R,P]
    rw [binaryPower_nat j,binaryPower_nat p,binaryPower_sub]
  rw [ratio,lengthFactor]

end

end OppermannP2.BrunBudget
