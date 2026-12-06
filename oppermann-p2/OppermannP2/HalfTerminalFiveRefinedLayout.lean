import OppermannP2.HalfTerminalFiveLayout
import OppermannP2.HalfTerminalFiveRefinedImplicit

/-! Use the stronger reciprocal coefficient enclosure past the width-four
layout's existing implicit threshold, keeping its actual prime blocks. -/

namespace OppermannP2.HalfTerminalFive.RefinedImplicit

open LegendreP2 FiniteSieve
open HalfJoint.ImplicitGroups (MassEdgeBound)
open HalfTerminalQuadratic (terminalHigh)

def layoutGroup (i : ℕ) : Group :=
  if i < 1248 then Layout.group i else intersectGroup Grid.Q terminalHigh (Layout.nominal i)

private theorem nominal_succ {i : ℕ} (later : 1248 ≤ i) :
    Layout.nominal (i+1)=Layout.nominal i+4 := by
  unfold Layout.nominal
  omega

theorem layout_group_score (i : ℕ) : (layoutGroup i).score = Layout.level (i+1) := by
  by_cases early : i < 1248
  · simpa only [layoutGroup,ite_eq_left early] using Layout.group_score i
  have later : 1248 ≤ i := by omega
  simp only [layoutGroup,ite_eq_right early,intersectGroup,HalfTerminalQuadratic.Implicit.group]
  rw [←nominal_succ later]
  simp only [Layout.level,ite_eq_right (by omega : ¬i+1≤1152),
    ite_eq_right (by omega : ¬i+1≤1248)]

theorem layout_certifies (bound : MassEdgeBound) (i : ℕ) :
    Greaves.GroupCertificate Grid.Q terminalHigh (Layout.block i) (layoutGroup i) 1 := by
  by_cases early : i < 1248
  · simpa only [layoutGroup,ite_eq_left early] using Layout.group_certificate bound i
  have later : 1248 ≤ i := by omega
  have left : Layout.nominal i=3200 ∨ 3202≤Layout.nominal i := by
    unfold Layout.nominal
    omega
  rw [Layout.implicit_block later,layoutGroup,ite_eq_right early,nominal_succ later]
  exact intersect_certifies bound (by decide) left

#print axioms layout_group_score
#print axioms layout_certifies

end OppermannP2.HalfTerminalFive.RefinedImplicit

