import OppermannP2.Analytic.ScoreSieveShiftSensitivity
import OppermannP2.Analytic.ScoreSieveReduction

/-! A uniform spatial bound for the shifted sieve implies a quantitative
count in each eligible open window. -/

namespace OppermannP2.ScoreSieveShiftedCount

open Finset Real LegendreP2 TentTailCount ScoreSieveShiftedMass
open ScoreSieveAverage ScoreSieveFirstLayer
open private holdsAt_of_counts from OppermannP2.Analytic.ScoreSieveReduction

noncomputable section

def SpatialBound (n A B : ℕ) : Prop :=
  |triangularMean (shiftWidth (logReference n)) (fun s =>
      average EulerScoreLaw.law (primesBelow (cutoff n)) (residue n A B s))| ≤
    (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * 0.0064

theorem count_of_spatial {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (spatial : SpatialBound n A B) :
    ((B-A:ℕ):ℝ) / (1000 * logReference n) < (((Ioo A B).filter IsP2).card:ℝ) := by
  have lp : 0 < logReference n := by linarith only [height]
  have hz : 3 ≤ cutoff n := by
    have e : (3:ℝ) ≤ (31/250)*logReference n+1 := by linarith only [height]
    exact e.trans (add_one_le_exp _)
  have main := (ScoreSieveShiftSensitivity.shifted_main theta height).le
  have mass := mass_of_averaged_bounds lp hz main (abs_le.mp spatial).1
  exact ScoreSieveCount.count_of_budget_at_1000 hn ha hab hb theta height length
    (margin := 0.00681-0.0064) (by norm_num) (by norm_num) mass

theorem holds_at_1821_of_spatial {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (lo : Nat.sqrt (2^1821) ≤ n)
    (spatial : ∀ side : Bool, SpatialBound n (TailModel.ends n side).1 (TailModel.ends n side).2) :
    HoldsAt n := by
  apply holdsAt_of_counts (by decide : 16 ≤ 1821) lo (by norm_num : (0:ℝ) ≤ 1000)
  intro side ha hab hb hn height length
  norm_num at height
  have ge : 1000 ≤ logReference n := by linarith only [height,log_two_gt_d9]
  exact count_of_spatial (by omega : 2 ≤ n) ha hab hb theta ge length (spatial side)

#print axioms count_of_spatial
#print axioms holds_at_1821_of_spatial

end
end OppermannP2.ScoreSieveShiftedCount
