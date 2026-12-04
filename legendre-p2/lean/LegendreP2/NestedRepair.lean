module

public import LegendreP2.NestedRepairedModel
public import LegendreP2.NestedSharpError

@[expose] public section

namespace LegendreP2.NestedAssembly
open NestedConclusion NestedModel NestedQuadrature

/-- End-to-end tail with larger constants than Table 1. The three ordinary
linear-sieve bounds remain explicit hypotheses. The presieve, the marked
sum, square loss and physical remainder use the actual target interval. -/
theorem inSquare_of_repaired_bounds {C co ce : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) (hc : 0≤co) (ho : co≤136) (he : ce≤140)
    (lo : repairedLower ce ≤ largeMean n 1 false)
    (hi : largeMean n 1 true ≤ c₀/3+co*0.00012)
    (upper : ∀ p∈marked n, let t:=Real.log p/L n
      Richert.unitCharge (y n) p*largeMean n p true ≤ 1.000001*(c₀*qWeight t+0.00012*co*wWeight t)) :
    InSquare n := by
  apply inSquare_of_sharp_main hd hn hl
  have vp : 0≤volume n := by
    unfold volume
    have v := (BlockSieve.V_pos (B:=sieving n) (fun p h => (Nat.mem_primesBelow.mp h).2)).le
    positivity
  exact (mul_le_mul_of_nonneg_right (by norm_num : (0.000116:ℝ)≤0.002196) vp).trans
    (repaired_main hd hl hc ho he lo hi upper)

end LegendreP2.NestedAssembly
