import OppermannP2.Analytic.TentTailCount

/-! The binary reference height shared by shifted main and remainder estimates. -/

namespace OppermannP2.TailHeight

open Real TentTailCount

noncomputable section

def height2 (n : ℕ) : ℝ := logReference n / log 2

theorem height2_log (n : ℕ) : height2 n*log 2 = logReference n := by
  unfold height2
  exact div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'

end
end OppermannP2.TailHeight
