module

public import LegendreP2.FullScoreSquare

@[expose] public section

namespace LegendreP2.NestedSquareLoss
open BlockSieve Cutpoints
noncomputable section

/-- For the actual exceptions with a repeated prime factor, the numerical
    square loss is below one millionth of H V(z). Only the same reciprocal
    prime estimate used elsewhere is needed for V(z). -/
theorem normalized {C : ℝ} (hd : Dusart56 C) {n : ℕ} (hn : 2 ≤ n)
    (hlog : 8900 ≤ Real.log ((n^2+2*n:ℕ):ℝ)) (P S : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Real.exp (0.124*Real.log ((n^2+2*n:ℕ):ℝ)))
    (hi : ∀ m ∈ S, n^2 < m ∧ m < (n+1)^2)
    (hr : ∀ m ∈ S, ∀ p : ℕ, p.Prime → p ∣ m →
      Real.exp (0.124*Real.log ((n^2+2*n:ℕ):ℝ)) ≤ p)
    (hs : ∀ m ∈ S, ¬Squarefree m) :
    (S.card:ℝ)/(2*n*V P) < 0.000001 :=
  FullScore.squarefree_exceptions hd hn ((by norm_num : (2500:ℝ) ≤ 8900).trans hlog) P S hp hi hr hs

end
end LegendreP2.NestedSquareLoss
