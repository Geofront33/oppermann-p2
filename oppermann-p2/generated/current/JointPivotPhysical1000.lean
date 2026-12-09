import JointPivotUniformPhysical

/-! Specialize the actual two-loss geometry to the common split for the 1000 ray. -/
namespace OppermannP2.JointPivotPhysical1000

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open HeadTailPhysicalCuts (suffixMode)
open ShiftedTailTransport (Cuts tailRowsAt tailColsAt testsAt)
open PivotRectangleSupport (RetainsTests)

noncomputable section

abbrev boundary : ℝ := 0.4425
abbrev gap : ℝ := JointPivotUniformPhysical.gap boundary
abbrev center := JointPivotUniformPhysical.center boundary
abbrev shortLoss := JointPivotUniformPhysical.shortLoss boundary
abbrev frozenWidth := JointPivotUniformPhysical.frozenWidth 1000

abbrev StoppedRow (n m c : ℕ) (h : ℝ) (x : Cell) (rest : List ℕ) :=
  JointPivotUniformPhysical.StoppedRow n m c boundary h x rest

abbrev NearRow (n m c : ℕ) (h : ℝ) (x : Cell) (k l : ℕ) (rest : List ℕ) :=
  JointPivotUniformPhysical.NearRow n m c boundary 1000 h x k l rest

theorem stopped_row {n s m c : ℕ} {terminal : ℕ → ℤ} {x : Cell} {h : ℝ}
    {C : Cuts n false} (chart : RetainsTests n s boundary terminal x C)
    (height : 1000 ≤ h) (scale : logReference n=h*log 2) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (hm : m∈tailRowsAt n boundary terminal x) (hc : c∈tailColsAt n boundary terminal x false)
    (test : testsAt n s boundary terminal C m c) : ∃ rest, StoppedRow n m c h x rest := by
  apply JointPivotUniformPhysical.stopped_row chart _ scale large choices hm hc test
  rw [scale]
  have cmp := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith only [cmp,Real.log_two_gt_d9]

theorem passing_near_row {n s m c : ℕ} {terminal : ℕ → ℤ} {x : Cell} {h : ℝ} {k l : ℕ}
    {C : Cuts n false} (chart : RetainsTests n s boundary terminal x C)
    (height : 1000 ≤ h) (scale : logReference n=h*log 2) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (hm : m∈tailRowsAt n boundary terminal x) (hc : c∈tailColsAt n boundary terminal x false)
    (test : testsAt n s boundary terminal C m c)
    (shortLo : (k:ℝ) ≤ shortLoss (suffixMode n c) h x.2)
    (shortHi : shortLoss (suffixMode n c) h x.2 ≤ (k:ℝ)+1)
    (areaLo : (l:ℝ) ≤ JointPivotPhysical1077.areaLoss h x)
    (areaHi : JointPivotPhysical1077.areaLoss h x ≤ (l:ℝ)+1) :
    ∃ rest, NearRow n m c h x k l rest :=
  JointPivotUniformPhysical.passing_near_row chart (by norm_num)
    (by linarith only [Real.log_two_gt_d9]) height scale large choices hm hc test
    shortLo shortHi areaLo areaHi

#print axioms passing_near_row

end
end OppermannP2.JointPivotPhysical1000
