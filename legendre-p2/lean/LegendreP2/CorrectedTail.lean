module

public import LegendreP2.NestedRepair
public import LegendreP2.NestedRepairedBJS
public import LegendreP2.NestedTau

@[expose] public section

namespace LegendreP2.NestedBJS
open NestedConclusion NestedAssembly
noncomputable section

/-- These are the unrounded sums in the corrected version of the positive
recurrence (31). The even index of the Lean array represents τ₁,τ₃,… . -/
def oddLoss := ∑' j : ℕ, NestedTau.tau (NestedTau.eps:ℝ) (NestedTau.gamma true) (2*j)
def evenLoss := ∑' j : ℕ, NestedTau.tau (NestedTau.eps:ℝ) (NestedTau.gamma true) (2*j+1)

/-- Corrected end-to-end result with the two true coefficient sums in the
raw analytic inequality. Its hypotheses leave the explicit prime estimate
and the analytic linear-sieve argument visible, without invoking Table 1. -/
theorem inSquare_of_corrected_sieve {C : ℝ} (hd : Cutpoints.Dusart56 C) {F f : ℝ→ℝ}
    (functions : SieveFunctions F f) (analytic : RawBJS F f oddLoss evenLoss)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) : InSquare n := by
  have bds := NestedTau.repaired_tsum true
  have main := repaired_main_of_bjs hd functions analytic (bds.1.trans (by norm_num : (134:ℝ)≤136))
    (bds.2.trans (by norm_num : (138:ℝ)≤140)) hn hl
  have vp : 0≤volume n := by
    unfold volume
    have v := (BlockSieve.V_pos (B:=sieving n) (fun p h => (Nat.mem_primesBelow.mp h).2)).le
    positivity
  exact inSquare_of_sharp_main hd hn hl ((mul_le_mul_of_nonneg_right (by norm_num : (0.000116:ℝ)≤0.002196) vp).trans main)

end
end LegendreP2.NestedBJS
