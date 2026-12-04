import OppermannP2.DyadicBand

/-! Exact integer endpoints of the first weighted D9 height cell. -/
namespace OppermannP2.WeightedFirstD9Interval

def lower : ℕ := 39979185306378968563257422628408021634525113511349236846592701953494509171
def upper : ℕ := 43597610722263513374342138242950308052115891409768736722277171769332505815

private def height (n : ℕ) : ℕ := (n^2+2*n)^4

private theorem height_mono : Monotone height := by
  intro x y xy
  unfold height
  exact Nat.pow_le_pow_left
    (Nat.add_le_add (Nat.pow_le_pow_left xy 2) (Nat.mul_le_mul_left _ xy)) 4

set_option exponentiation.threshold 10000 in
private theorem endpoints :
    height (lower-1) < 2^1956 ∧ 2^1956 ≤ height lower ∧
    height upper < 2^1957 ∧ 2^1957 ≤ height (upper+1) := by decide +kernel

/-- The consecutive integers covered by quarter score 1956. -/
theorem height_iff (n : ℕ) :
    (2^1956 ≤ (n^2+2*n)^4 ∧ (n^2+2*n)^4 < 2^1957) ↔ lower ≤ n ∧ n ≤ upper := by
  change (_ ≤ height n ∧ height n < _) ↔ _
  constructor
  · rintro ⟨left,right⟩
    constructor
    · by_contra! bad
      exact (not_lt_of_ge left)
        ((height_mono (show n≤lower-1 by omega)).trans_lt endpoints.1)
    · by_contra! bad
      exact (not_le_of_gt right)
        (endpoints.2.2.2.trans (height_mono (show upper+1≤n by omega)))
  · rintro ⟨left,right⟩
    exact ⟨endpoints.2.1.trans (height_mono left),
      (height_mono right).trans_lt endpoints.2.2.1⟩

end OppermannP2.WeightedFirstD9Interval
