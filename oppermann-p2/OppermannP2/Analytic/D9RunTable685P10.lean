import OppermannP2.Analytic.D9RunTableFast685

namespace OppermannP2.D9Terminal.H685

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 310 4=true := by decide +kernel

private theorem checked0 : checkRuns 310 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 310 4=7431425904 := by decide +kernel

private theorem valid0 : checkRuns 310 4=true := checked0

private theorem paid0 : (∑ i∈Ico 310 314,runSpatial i)=7431425904 :=
  @append_run_cost 310 310 4 0 7431425904 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 314 1=true := by decide +kernel

private theorem checked4 : checkRuns 314 1=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 314 1=1839175192 := by decide +kernel

private theorem valid4 : checkRuns 310 5=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 310 315,runSpatial i)=9270601096 :=
  @append_run_cost 310 314 1 7431425904 1839175192 (by decide) paid0 word4

theorem checked_run_part10 : checkRuns 310 5=true := valid4

theorem paid_run_part10 : (∑ i∈Ico 310 315,runSpatial i)=9270601096 := paid4

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H685
