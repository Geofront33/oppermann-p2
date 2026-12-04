import OppermannP2.Analytic.D9RunTableFast722

namespace OppermannP2.D9Terminal.H722

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 334 1=true := by decide +kernel

private theorem checked0 : checkRuns 334 1=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 334 1=1627260203 := by decide +kernel

private theorem valid0 : checkRuns 334 1=true := checked0

private theorem paid0 : (∑ i∈Ico 334 335,runSpatial i)=1627260203 :=
  @append_run_cost 334 334 1 0 1627260203 (by decide) (by simp only [Ico_self,sum_empty]) word0

theorem checked_run_part11 : checkRuns 334 1=true := valid0

theorem paid_run_part11 : (∑ i∈Ico 334 335,runSpatial i)=1627260203 := paid0

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H722
