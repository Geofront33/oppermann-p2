import OppermannP2.WeightedFirstD9Interval

namespace OppermannP2.AdaptiveD9HeightBand

def height (n : ℕ) : ℕ := (n^2+2*n)^4

theorem height_mono : Monotone height := by
  intro x y xy
  unfold height
  exact Nat.pow_le_pow_left
    (Nat.add_le_add (Nat.pow_le_pow_left xy 2) (Nat.mul_le_mul_left _ xy)) 4

theorem height_iff {lo hi a b : ℕ} (endpoints :
    height (lo-1) < 2^a ∧ 2^a ≤ height lo ∧ height hi < 2^b ∧ 2^b ≤ height (hi+1))
    (n : ℕ) : (2^a ≤ height n ∧ height n < 2^b) ↔ lo ≤ n ∧ n ≤ hi := by
  constructor
  · rintro ⟨left,right⟩
    constructor
    · by_contra! bad
      exact (not_lt_of_ge left) ((height_mono (show n≤lo-1 by omega)).trans_lt endpoints.1)
    · by_contra! bad
      exact (not_le_of_gt right) (endpoints.2.2.2.trans (height_mono (show hi+1≤n by omega)))
  · rintro ⟨left,right⟩
    exact ⟨endpoints.2.1.trans (height_mono left), (height_mono right).trans_lt endpoints.2.2.1⟩

end OppermannP2.AdaptiveD9HeightBand
