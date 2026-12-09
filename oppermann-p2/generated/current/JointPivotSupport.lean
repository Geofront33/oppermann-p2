import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Score constraints shared by the long-column and short-row moments.
The same short and area losses apply to both ends of a stopped word. -/

namespace OppermannP2.JointPivotSupport

theorem head_and_pivot {gap center loss slack excess head pivot suffix degree : ℝ}
    (degree_nonnegative : 0 ≤ degree) (center_eq : gap=(degree+1)*center)
    (excess_pos : 0 ≤ excess) (budget : head+suffix=gap-slack-excess)
    (short : gap+center-loss ≤ head+pivot+suffix)
    (checked : head+degree*pivot ≤ gap) :
    center-loss+slack ≤ pivot ∧ head ≤ center+degree*(loss-slack) := by
  have pivot_min : center-loss+slack ≤ pivot := by
    linarith only [short,budget,excess_pos]
  have reduced := mul_le_mul_of_nonneg_left pivot_min degree_nonnegative
  exact ⟨pivot_min,by nlinarith only [center_eq,checked,reduced]⟩

theorem checked_residual {center loss slack head pivot headLog pivotLog cofactorLog : ℝ}
    (head_bound : headLog ≤ head) (pivot_bound : pivotLog ≤ pivot)
    (checked : head+2*pivot ≤ 3*center)
    (pivot_min : center-loss+slack ≤ pivot)
    (row : 4*center-loss ≤ headLog+pivotLog+cofactorLog) :
    2*center-2*loss+slack ≤ cofactorLog := by
  linarith only [head_bound,pivot_bound,checked,pivot_min,row]

theorem area_loss_bounds {level longLog shortLog areaLoss slack charged actual pad round : ℝ}
    (area : longLog+shortLog+areaLoss=level) (charge : charged+slack=level)
    (actual_min : longLog+shortLog ≤ actual) (actual_max : actual ≤ longLog+shortLog+pad)
    (charged_min : actual ≤ charged) (charged_max : charged ≤ actual+round) (slack_pos : 0 ≤ slack) :
    max 0 (areaLoss-pad-round) ≤ slack ∧ slack ≤ areaLoss := by
  refine ⟨max_le slack_pos ?_,?_⟩ <;>
    linarith only [area,charge,actual_min,actual_max,charged_min,charged_max]

theorem last_middle_cap {level gap areaLoss slack longLog shortLog charge head pivot middle : ℝ}
    (area : longLog+shortLog+areaLoss=level) (column : longLog ≤ charge)
    (ordered : pivot ≤ head) (pivot_min : shortLog-gap+slack ≤ pivot)
    (checked : charge+head+2*middle ≤ level) :
    2*middle ≤ gap+areaLoss-slack := by
  linarith only [area,column,ordered,pivot_min,checked]

/-- The width of a joint prime interval, divided by height, can be
frozen at its first height even when the rounding allowance grows. -/
theorem relative_joint_width {h₀ h f l pad slope : ℝ}
    (anchorPos : 0 < h₀) (height : h₀ ≤ h) (f0 : 0 ≤ f) :
    (f-max 0 (l-pad-slope*h))/h ≤
      max slope ((f-max 0 (l-pad-slope*h₀))/h₀) := by
  have hp : 0 < h := anchorPos.trans_le height
  have area : (f-max 0 (l-pad-slope*h))/h ≤ (f-l+pad)/h+slope := by
    have lower := le_max_right 0 (l-pad-slope*h)
    apply (div_le_iff₀ hp).mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [lower]
  by_cases c : 0 ≤ f-l+pad
  · have anchorBound : (f-max 0 (l-pad-slope*h))/h ≤ (f-max 0 (l-pad-slope*h₀))/h₀ := by
      by_cases atZero : l-pad-slope*h₀ ≤ 0
      · rw [max_eq_left atZero,sub_zero]
        exact (div_le_div_of_nonneg_right
          (sub_le_self _ (le_max_left _ _)) hp.le).trans (div_le_div_of_nonneg_left f0 anchorPos height)
      · rw [max_eq_right (le_of_not_ge atZero)]
        have anchorEq : (f-(l-pad-slope*h₀))/h₀ = (f-l+pad)/h₀+slope := by
          apply (div_eq_iff anchorPos.ne').mpr
          rw [add_mul,div_mul_cancel₀ _ anchorPos.ne']
          linarith only
        rw [anchorEq]
        exact area.trans (by linarith only [div_le_div_of_nonneg_left c anchorPos height])
    exact anchorBound.trans (le_max_right _ _)
  · have cneg : (f-l+pad)/h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge c) hp.le
    have lower := le_max_left slope ((f-max 0 (l-pad-slope*h₀))/h₀)
    exact area.trans (by linarith only [cneg,lower])

#print axioms head_and_pivot
#print axioms checked_residual
#print axioms area_loss_bounds
#print axioms last_middle_cap
#print axioms relative_joint_width

end OppermannP2.JointPivotSupport
