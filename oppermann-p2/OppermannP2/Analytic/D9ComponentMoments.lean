import OppermannP2.Analytic.D9GeometricRun
import Mathlib.Analysis.Real.Sqrt

/-! Charge a run of D7 rectangles with moments of the common support
profile, preserving the different rates of decay of the three terms. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget

private theorem binary_add (x y : ℝ) : binaryPower (x+y)=binaryPower x*binaryPower y :=
  rpow_add (by norm_num) x y

noncomputable def momentDecay (slope distance : ℝ) : ℝ := binaryPower (-slope*distance)

noncomputable def componentMoment {ι : Type*} (s : Finset ι) (weight distance : ι → ℝ)
    (slope : ℝ) : ℝ :=
  ∑ k ∈ s, weight k * momentDecay slope (distance k)

private theorem momentDecay_pos (slope distance : ℝ) : 0 < momentDecay slope distance :=
  binaryPower_pos _

theorem componentMoment_nonneg {ι : Type*} (s : Finset ι) {weight distance : ι → ℝ}
    (nonnegative : ∀ k ∈ s, 0 ≤ weight k) (slope : ℝ) :
    0 ≤ componentMoment s weight distance slope :=
  sum_nonneg fun k hk => mul_nonneg (nonnegative k hk) (momentDecay_pos ..).le

private theorem momentDecay_split (eta rate distance : ℝ) :
    momentDecay eta distance * momentDecay (2*rate-eta) distance =
      momentDecay rate distance ^ 2 := by
  unfold momentDecay
  rw [←binary_add,pow_two,←binary_add]
  congr 1
  ring

theorem weighted_norm_bound {ι : Type*} (s : Finset ι) (weight distance : ι → ℝ)
    (nonnegative : ∀ k, 0 ≤ weight k) (A B C a b c eta : ℝ) :
    (∑ k ∈ s, weight k * sqrt ((A*momentDecay a (distance k))^2+
      (B*momentDecay b (distance k))^2+(C*momentDecay c (distance k))^2)) ≤
      sqrt (componentMoment s weight distance eta *
        (A^2*componentMoment s weight distance (2*a-eta)+
         B^2*componentMoment s weight distance (2*b-eta)+
         C^2*componentMoment s weight distance (2*c-eta))) := by
  let f (k : ι) := weight k * momentDecay eta (distance k)
  let g (k : ι) := weight k * (A^2*momentDecay (2*a-eta) (distance k)+
    B^2*momentDecay (2*b-eta) (distance k)+C^2*momentDecay (2*c-eta) (distance k))
  have hp (t : ℝ) (k : ι) : 0 ≤ momentDecay t (distance k) := (momentDecay_pos ..).le
  have hf (k : ι) : 0 ≤ f k := mul_nonneg (nonnegative k) (hp _ k)
  have hg (k : ι) : 0 ≤ g k :=
    mul_nonneg (nonnegative k) (add_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg A) (hp _ k)) (mul_nonneg (sq_nonneg B) (hp _ k)))
      (mul_nonneg (sq_nonneg C) (hp _ k)))
  have expand (k : ι) :
      f k*g k = (weight k)^2*((A*momentDecay a (distance k))^2+
        (B*momentDecay b (distance k))^2+(C*momentDecay c (distance k))^2) := by
    calc
      _ = (weight k)^2*
          (A^2*(momentDecay eta (distance k)*momentDecay (2*a-eta) (distance k))+
           B^2*(momentDecay eta (distance k)*momentDecay (2*b-eta) (distance k))+
           C^2*(momentDecay eta (distance k)*momentDecay (2*c-eta) (distance k))) := by
        dsimp [f,g]
        ring
      _ = _ := by rw [momentDecay_split,momentDecay_split,momentDecay_split]; ring
  calc
    _ = ∑ k ∈ s, sqrt (f k)*sqrt (g k) := by
      apply sum_congr rfl
      intro k _
      rw [←sqrt_mul (hf k),expand,sqrt_mul (sq_nonneg _),sqrt_sq (nonnegative k)]
    _ ≤ sqrt (∑ k ∈ s, f k)*sqrt (∑ k ∈ s, g k) := sum_sqrt_mul_sqrt_le s hf hg
    _ = _ := by
      rw [←sqrt_mul (sum_nonneg fun k _ => hf k)]
      congr 2
      simp only [g,componentMoment,mul_add,sum_add_distrib,mul_sum]
      apply congrArg₂ (· + ·)
      · apply congrArg₂ (· + ·) <;> exact sum_congr rfl (fun _ _ => by ring)
      · exact sum_congr rfl (fun _ _ => by ring)

/-- The three exponents when the ordinary modulus bit is the short axis. -/
theorem ordinary_component_decays {r k j t a : ℕ} (inside : k≤r) :
    binaryPower ((diagonalNumerator (r-k) t j a:ℝ)/8) =
      binaryPower ((diagonalNumerator r t j a:ℝ)/8)*momentDecay 1 k ∧
    binaryPower ((positiveNumerator (r-k) t j a:ℝ)/32) =
      binaryPower ((positiveNumerator r t j a:ℝ)/32)*momentDecay (3/4) k ∧
    binaryPower ((negativeNumerator (r-k) t j a:ℝ)/32) =
      binaryPower ((negativeNumerator r t j a:ℝ)/32)*momentDecay (5/4) k := by
  constructor
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [diagonalNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring
  constructor
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [positiveNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [negativeNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring

/-- The three exponents when the prime bit is the short axis. -/
theorem prime_component_decays {r k j p a : ℕ} (inside : k≤r) :
    binaryPower ((diagonalNumerator p (r-k) j a:ℝ)/8) =
      binaryPower ((diagonalNumerator p r j a:ℝ)/8)*momentDecay 1 k ∧
    binaryPower ((positiveNumerator p (r-k) j a:ℝ)/32) =
      binaryPower ((positiveNumerator p r j a:ℝ)/32)*momentDecay (1/2) k ∧
    binaryPower ((negativeNumerator p (r-k) j a:ℝ)/32) =
      binaryPower ((negativeNumerator p r j a:ℝ)/32)*momentDecay 1 k := by
  constructor
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [diagonalNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring
  constructor
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [positiveNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [negativeNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring

theorem ordinary_d6_component_decays {r k t a : ℕ} (inside : k≤r) :
    binaryPower ((diagonalNumerator (r-k) t (r-k) a:ℝ)/8) =
      binaryPower ((diagonalNumerator r t r a:ℝ)/8)*momentDecay (1/2) k ∧
    binaryPower ((positiveNumerator (r-k) t (r-k) a:ℝ)/32) =
      binaryPower ((positiveNumerator r t r a:ℝ)/32)*momentDecay 1 k ∧
    binaryPower ((negativeNumerator (r-k) t (r-k) a:ℝ)/32) =
      binaryPower ((negativeNumerator r t r a:ℝ)/32)*momentDecay 1 k := by
  constructor
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [diagonalNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring
  constructor
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [positiveNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring
  · rw [momentDecay, ←binary_add]
    congr 1
    simp only [negativeNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_sub inside]
    ring

#print axioms weighted_norm_bound
#print axioms ordinary_component_decays
#print axioms prime_component_decays
#print axioms ordinary_d6_component_decays

end OppermannP2.D9CoarseProfile
