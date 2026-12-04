import OppermannP2.Analytic.AdaptivePairD6Normalize
import OppermannP2.Analytic.AdaptiveProfileSeeds

/-! Directed prices of the binary pair rectangles at denominator 2^43. -/

namespace OppermannP2.AdaptivePairD6Words

open Real LegendreP2 BrunBudget
open private grid_upper from OppermannP2.Analytic.AdaptiveProfileSeeds

def powers (p t a : ℕ) : Powers :=
  ⟨Grid.upper (16*diagonalNumerator p t p a),
    Grid.upper (4*positiveNumerator p t p a), Grid.upper (4*negativeNumerator p t p a), unit⟩

/-- The three archived powers use denominator 128 in the grid. -/
theorem powers_sound (p t a : ℕ) :
    binaryPower ((diagonalNumerator p t p a:ℝ)/8) ≤ value (powers p t a).diagonal ∧
    binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤ value (powers p t a).positive ∧
    binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ value (powers p t a).negative := by
  have base (r d : ℤ) (hd : 0 < d) (good : r*d = 128) (m : ℤ) :
      binaryPower (m/d) ≤ value (Grid.upper (r*m)) := by
    have e : ((r*m:ℤ):ℝ)/128 = (m:ℝ)/d := by
      have h : (r:ℝ)*d = 128 := by exact_mod_cast good
      have dne : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast
      field_simp
      linear_combination (m:ℝ)*h
    have raw := grid_upper (r*m)
    rw [e] at raw
    simpa only [binaryPower, AdaptiveWords.profileValue, value, unit, Nat.cast_pow, Nat.cast_ofNat] using raw
  exact ⟨base 16 8 (by decide) (by decide) _,base 4 32 (by decide) (by decide) _,
    base 4 32 (by decide) (by decide) _⟩

def primeWord (p : ℕ) : ℕ := fractionWord 1001 (690*p)

def modes (P : Powers) (rho diag pos neg : ℕ) : ℕ :=
  let root := upperRoot (rho*unit)
  let d := scaleWord (scaleWord P.diagonal 255 100) diag 100
  let h := scaleWord (scaleWord P.positive 66 10) pos 100
  let l := scaleWord (scaleWord P.negative 2782 100) neg 100
  d + productWord root h + productWord (upperRoot (root*unit)) l

def leftWord (p t a rho tau : ℕ) : ℕ :=
  productWord (upperRoot (productWord rho tau*unit)) (modes (powers p t a) rho 77 62 71)

def rightWord (p t a rho tau : ℕ) : ℕ :=
  scaleWord (BrunD6Budget.word (powers p t a) rho tau) 77 100

private theorem nn (w : ℕ) : 0 ≤ value w := by unfold value; positivity

private theorem pow_words {p t a : ℕ} :
    2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) ≤ value (scaleWord (powers p t a).diagonal 255 100) ∧
    6.60*binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤ value (scaleWord (powers p t a).positive 66 10) ∧
    27.82*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ value (scaleWord (powers p t a).negative 2782 100) := by
  obtain ⟨a0,a1,a2⟩ := powers_sound p t a
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left a0 (by norm_num)).trans (by
      rw [show (2.55:ℝ)=255/100 by norm_num]
      simpa only [Nat.cast_ofNat] using scaleWord_sound (powers p t a).diagonal 255 100 (by decide))
  · exact (mul_le_mul_of_nonneg_left a1 (by norm_num)).trans (by
      rw [show (6.60:ℝ)=66/10 by norm_num]
      simpa only [Nat.cast_ofNat] using scaleWord_sound (powers p t a).positive 66 10 (by decide))
  · exact (mul_le_mul_of_nonneg_left a2 (by norm_num)).trans (by
      rw [show (27.82:ℝ)=2782/100 by norm_num]
      simpa only [Nat.cast_ofNat] using scaleWord_sound (powers p t a).negative 2782 100 (by decide))

private theorem fourth_le (rho : ℕ) :
    (value rho)^(1/4:ℝ) ≤ value (upperRoot (upperRoot (rho*unit)*unit)) := by
  rw [show (value rho)^(1/4:ℝ) = sqrt (sqrt (value rho)) by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (nn rho)]
    norm_num]
  exact (sqrt_le_sqrt (rootWord_sound rho)).trans (rootWord_sound _)

private theorem round_root (rho tau : ℕ) :
    sqrt (value rho*value tau) ≤ value (upperRoot (productWord rho tau*unit)) :=
  (sqrt_le_sqrt (productWord_sound rho tau)).trans (rootWord_sound _)

private theorem mode_bound {p t a r d h l : ℕ} :
    ((d:ℝ)/100)*(2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8)) +
    sqrt (value r)*(((h:ℝ)/100)*(6.60*binaryPower ((positiveNumerator p t p a:ℝ)/32))) +
    (value r)^(1/4:ℝ)*(((l:ℝ)/100)*(27.82*binaryPower ((negativeNumerator p t p a:ℝ)/32)))
      ≤ value (modes (powers p t a) r d h l) := by
  obtain ⟨a0,a1,a2⟩ := pow_words (p:=p) (t:=t) (a:=a)
  have d0 := (mul_le_mul_of_nonneg_left a0 (show 0 ≤ (d:ℝ)/100 by positivity)).trans
    (scaleWord_sound _ d 100 (by decide))
  have d1 := (mul_le_mul_of_nonneg_left a1 (show 0 ≤ (h:ℝ)/100 by positivity)).trans
    (scaleWord_sound _ h 100 (by decide))
  have d2 := (mul_le_mul_of_nonneg_left a2 (show 0 ≤ (l:ℝ)/100 by positivity)).trans
    (scaleWord_sound _ l 100 (by decide))
  have s1 := (mul_le_mul (rootWord_sound r) d1
    (by have := (binaryPower_pos ((positiveNumerator p t p a:ℝ)/32)).le; positivity) (nn _)).trans
    (productWord_sound _ _)
  have s2 := (mul_le_mul (fourth_le r) d2
    (by have := (binaryPower_pos ((negativeNumerator p t p a:ℝ)/32)).le; positivity) (nn _)).trans
    (productWord_sound _ _)
  simpa only [modes,value,Nat.cast_add,add_div] using add_le_add (add_le_add d0 s1) s2

/-- Exact rounding in the orientation that expands the smaller prime. -/
theorem left_sound (p t a rho tau : ℕ) :
    sqrt (value rho*value tau)*(
      0.77*2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
      0.62*6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
      0.71*27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32))
      ≤ value (leftWord p t a rho tau) := by
  have inside := mode_bound (p:=p) (t:=t) (a:=a) (r:=rho) (d:=77) (h:=62) (l:=71)
  have e :
      0.77*2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
      0.62*6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
      0.71*27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤
        value (modes (powers p t a) rho 77 62 71) := by
    convert inside using 1
    push_cast
    ring
  have rv := nn rho
  unfold leftWord
  exact (mul_le_mul (round_root _ _) e
    (by have p0 := (binaryPower_pos ((diagonalNumerator p t p a:ℝ)/8)).le
        have p1 := (binaryPower_pos ((positiveNumerator p t p a:ℝ)/32)).le
        have p2 := (binaryPower_pos ((negativeNumerator p t p a:ℝ)/32)).le
        positivity) (nn _)).trans (productWord_sound _ _)

/-- Exact rounding in the orientation that expands the product axis. -/
theorem right_sound (p t a rho tau : ℕ) :
    0.77*sqrt (value rho*value tau)*(
      2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
      6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
      27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32))
      ≤ value (rightWord p t a rho tau) := by
  have inside := mode_bound (p:=p) (t:=t) (a:=a) (r:=rho) (d:=100) (h:=100) (l:=100)
  have scale_id (w : ℕ) : scaleWord w 100 100 = w := by
    unfold scaleWord ceilDiv
    omega
  have modes_eq : modes (powers p t a) rho 100 100 100 =
      scaleWord (powers p t a).diagonal 255 100 +
        productWord (upperRoot (rho*unit)) (scaleWord (powers p t a).positive 66 10) +
        productWord (upperRoot (upperRoot (rho*unit)*unit)) (scaleWord (powers p t a).negative 2782 100) := by
    unfold modes
    simp only [scale_id]
  have e :
      2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
      6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
      27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤
        value (modes (powers p t a) rho 100 100 100) := by
    convert inside using 1
    push_cast
    ring
  rw [modes_eq] at e
  have rv := nn rho
  have unscaled : sqrt (value rho*value tau)*(
      2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
      6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
      27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32))
        ≤ value (BrunD6Budget.word (powers p t a) rho tau) := by
    exact (mul_le_mul (round_root _ _) e
      (by have p0 := (binaryPower_pos ((diagonalNumerator p t p a:ℝ)/8)).le
          have p1 := (binaryPower_pos ((positiveNumerator p t p a:ℝ)/32)).le
          have p2 := (binaryPower_pos ((negativeNumerator p t p a:ℝ)/32)).le
          positivity) (nn _)).trans (productWord_sound _ _)
  rw [mul_assoc]
  unfold rightWord
  apply (mul_le_mul_of_nonneg_left unscaled (by norm_num : (0:ℝ) ≤ 0.77)).trans
  rw [show (0.77:ℝ)=77/100 by norm_num]
  simpa only [Nat.cast_ofNat] using scaleWord_sound (BrunD6Budget.word (powers p t a) rho tau) 77 100 (by decide)

end OppermannP2.AdaptivePairD6Words
