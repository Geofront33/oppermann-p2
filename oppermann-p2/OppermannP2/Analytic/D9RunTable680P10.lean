import OppermannP2.Analytic.D9RunTableFast680

namespace OppermannP2.D9Terminal.H680

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 310 2=true := by decide +kernel

private theorem checked0 : checkRuns 310 2=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 310 2=3805835091 := by decide +kernel

private theorem valid0 : checkRuns 310 2=true := checked0

private theorem paid0 : (∑ i∈Ico 310 312,runSpatial i)=3805835091 :=
  @append_run_cost 310 310 2 0 3805835091 (by decide) (by simp only [Ico_self,sum_empty]) word0

theorem checked_run_part10 : checkRuns 310 2=true := valid0

theorem paid_run_part10 : (∑ i∈Ico 310 312,runSpatial i)=3805835091 := paid0

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H680
