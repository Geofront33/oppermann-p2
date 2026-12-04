import OppermannP2.Analytic.D9CoarseRectangle
import OppermannP2.Analytic.BrunHeightDecay

/-! Carry the direct D5 price from an earlier quarter score to a later one. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunFourier

private theorem scaledPower {x y g : ℝ} (h : x ≤ g+y) :
    binaryPower x ≤ binaryPower g*binaryPower y := by
  unfold binaryPower
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- Both branches of D5 decay at least as fast as the common height factor. -/
theorem direct_price_height {n A p t a₀ a : ℕ} (hn : 1999 ≤ n) (height : a₀ ≤ a)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {rho tau first second : ℕ} (mCount : (M.card:ℝ) ≤ value tau*(2:ℝ)^t)
    (bCount : (B.card:ℝ) ≤ value rho*(2:ℝ)^p)
    (firstPower : PowerWord (8*((t:ℤ)+p)-a₀) 8 first)
    (secondPower : PowerWord (4*(2*((t:ℤ)+p))-a₀) 4 second) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (directWord rho tau first second) := by
  let x (b : ℕ) := binaryPower (((8*((t:ℤ)+p)-b:ℤ):ℝ)/8)
  let y (b : ℕ) := binaryPower (((4*(2*((t:ℤ)+p))-b:ℤ):ℝ)/4)
  let g := heightDecay a₀ a
  have hg : 0 ≤ g := (heightDecay_pos a₀ a).le
  have ordered : (a₀:ℝ) ≤ a := Nat.cast_le.mpr height
  have linear : x a ≤ g*x a₀ := by
    dsimp [x,g,heightDecay]
    apply scaledPower
    push_cast
    linarith only [ordered]
  have quadratic : y a ≤ g*y a₀ := by
    dsimp [y,g,heightDecay]
    apply scaledPower
    push_cast
    linarith only [ordered]
  have quadratic' : (200/99:ℝ)*y a ≤ g*((200/99:ℝ)*y a₀) :=
    (mul_le_mul_of_nonneg_left quadratic (by norm_num)).trans_eq (by ring)
  have both : min (x a) ((200/99:ℝ)*y a) ≤ g*min (x a₀) ((200/99:ℝ)*y a₀) :=
    (min_le_min linear quadratic').trans_eq (mul_min_of_nonneg _ _ hg).symm
  have density : 0 ≤ value (productWord rho tau) := by unfold value; positivity
  calc
    _ ≤ value (productWord rho tau)*min (x a) ((200/99:ℝ)*y a) :=
      direct_normalized hn score M B w c mbox bbox mw bc mCount bCount
    _ ≤ value (productWord rho tau)*(g*min (x a₀) ((200/99:ℝ)*y a₀)) :=
      mul_le_mul_of_nonneg_left both density
    _ = g*(value (productWord rho tau)*min (x a₀) ((200/99:ℝ)*y a₀)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (direct_word_bound firstPower secondPower) hg

#print axioms direct_price_height

end OppermannP2.D9CoarseProfile
