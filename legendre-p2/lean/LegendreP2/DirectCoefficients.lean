module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2.DirectGrid

/-- Upper bounds for fₙ/(2e²h) at the first twenty layers, rounded upward to
multiples of 10⁻⁸. Index 1 denotes f₁. -/
def coeffNum (n : ℕ) : ℕ :=
  #[0,100000000,33308346,15144294,9437378,6908465,4524951,3531790,2340223,1856155,
    1233944,983290,654328,522167,347584,277506,184742,147518,98209,78424,52211][n]?.getD 0

/-- The analytic contraction in Lemma 10 bounds all subsequent layers. -/
def coeff (n : ℕ) : ℚ :=
  if n≤20 then (coeffNum n:ℚ)/10^8 else ((coeffNum 20:ℚ)/10^8)*(0.9607:ℚ)^(n-20)

theorem coeff_nonneg (n : ℕ) : 0≤coeff n := by unfold coeff; split <;> positivity

theorem coeff_succ {n : ℕ} (hn : 20≤n) : coeff (n+1) = 0.9607*coeff n := by
  unfold coeff
  rw [if_neg (by omega : ¬n+1≤20)]
  by_cases eqn : n=20
  · subst n; norm_num [coeffNum]
  · rw [if_neg (by omega : ¬n≤20),show n+1-20=(n-20)+1 by omega,pow_succ]; ring

end LegendreP2.DirectGrid
