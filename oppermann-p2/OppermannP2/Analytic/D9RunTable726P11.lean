import OppermannP2.Analytic.D9RunTableFast726

namespace OppermannP2.D9Terminal.H726

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 334 3=true := by decide +kernel

private theorem checked0 : checkRuns 334 3=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 334 3=5191219461 := by decide +kernel

private theorem valid0 : checkRuns 334 3=true := checked0

private theorem paid0 : (∑ i∈Ico 334 337,runSpatial i)=5191219461 :=
  @append_run_cost 334 334 3 0 5191219461 (by decide) (by simp only [Ico_self,sum_empty]) word0

theorem checked_run_part11 : checkRuns 334 3=true := valid0

theorem paid_run_part11 : (∑ i∈Ico 334 337,runSpatial i)=5191219461 := paid0

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H726
