module

public import LegendreP2.ScorePolynomial
public import LegendreP2.NestedModelRatios
public import LegendreP2.NestedWeightedBridge
public import LegendreP2.NestedLocal

@[expose] public section

namespace LegendreP2.NestedAssembly
open CompletePrimes NestedSupportCount

/-- The two actual small-sieve means in the local bound, certified at once
for every interval above the nested sieve cutoff. -/
theorem certified_small_means {n : ℕ} (h : 8900≤NestedConclusion.L n) :
    0.998621 < smallMean n false ∧ smallMean n true < 1.001405 := by
  rw [smallMean,smallMean,small_total_eq_weighted h,small_total_eq_weighted h,Vs,ScorePolynomial.small_set h]
  have pos : 0<BlockSieve.V (primeSet smallLimit) := BlockSieve.V_pos (fun p hp =>
    ((primeSet_spec (by decide +kernel : smallLimit≤limit) p).mp hp).2)
  have lo := NestedModelRatios.ratios.1
  have hi := NestedModelRatios.ratios.2
  rw [show (1-0.001379:ℝ)=0.998621 by norm_num] at lo
  rw [show (1+0.001405:ℝ)=1.001405 by norm_num] at hi
  exact ⟨(lt_div_iff₀ pos).mpr lo,(div_lt_iff₀ pos).mpr hi⟩

end LegendreP2.NestedAssembly
