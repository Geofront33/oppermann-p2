import OppermannP2.Analytic.D9CoarseProfile
import OppermannP2.Analytic.D9TerminalSpatial

/-! The support words bound exactly the modulus bits used by the half-window rectangles. -/

namespace OppermannP2.D9CoarseProfile

open Finset LegendreP2 LegendreP2.Rosser LegendreP2.Rosser.Groups
open DyadicRosserSchedule DyadicBlockMachine DyadicBlockMachine.PriceWords
open scoped Classical

private theorem steps_eq {z : ℕ} (cut : 4 < z) :
    HighMarkedRosser.steps z = schedule ScoredSieve.noClip z := by
  unfold HighMarkedRosser.steps ScoredSieve.atThreshold
  apply List.filter_eq_self.mpr
  intro s hs
  have lab := label hs
  have eq : DyadicPrimeMass.boundary z ^ 4 = (2:ℝ)^z := by
    unfold DyadicPrimeMass.boundary
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (z:ℝ)/4*(4:ℕ) = z by push_cast; ring, Real.rpow_natCast]
  have power := (score_iff lab.1.pos).mp (lab.2.1.trans_le lab.2.2)
  have strict : s.prime^4 < 2^z := by
    refine lt_of_le_of_ne power ?_
    intro same
    exact (ne_of_gt cut) (prime_endpoint lab.1 same).2
  apply decide_eq_true
  have boundaryNonneg : 0 ≤ DyadicPrimeMass.boundary z := by
    unfold DyadicPrimeMass.boundary
    positivity
  apply (pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) boundaryNonneg (by decide : 4 ≠ 0)).mp
  rw [eq]
  exact_mod_cast strict

theorem modulus_box (a : D9Terminal.Anchor) (cut : 4 < a.cutoff) (j r : ℕ) :
    D9Terminal.moduliInBit a j r = modulusBox (schedule ScoredSieve.noClip a.cutoff) j r := by
  ext d
  simp only [D9Terminal.moduliInBit, modulusBox, mem_filter]
  rw [← steps_eq cut]
  change (_ ∧ _) ↔ (d ∈ HighMarkedRosser.upperModuli a.cutoff j ∧ _)
  refine and_congr_right fun hd => ?_
  have pos := (HighMarkedRosser.squarefree hd).ne_zero
  rw [← (Nat.le_log2 pos), ← pow_succ', ← (Nat.log2_lt pos)]
  omega

theorem modulus_count (a : D9Terminal.Anchor) (cut : 4 < a.cutoff) {j q r : ℕ}
    (live : r < q-2) (top : j ≤ 4*q) (profile : ℕ → ℕ → ℕ)
    (profileBound : ∀ s, 3 ≤ s → s ≤ 15 →
      support CompletePrimes.score (profileSeed s) (schedule ScoredSieve.noClip a.cutoff) true j ≤
        val (profile s j)) :
    ((D9Terminal.moduliInBit a j r).card:ℝ) ≤ val (supportWord profile q j r)*(2:ℝ)^r := by
  rw [modulus_box a cut]
  have bound := supportWord_sound ScoredSieve.noClip a.cutoff j r q live top profile profileBound
  simpa only [abs_modulusSign, sum_const, nsmul_eq_mul, mul_one] using bound

#print axioms modulus_count

end OppermannP2.D9CoarseProfile
