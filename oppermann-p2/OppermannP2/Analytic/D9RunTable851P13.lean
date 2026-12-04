import OppermannP2.Analytic.D9RunTableFast851

namespace OppermannP2.D9Terminal.H851

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 397 1=true := by decide +kernel

private theorem checked0 : checkRuns 397 1=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 397 1=1597206385 := by decide +kernel

private theorem valid0 : checkRuns 397 1=true := checked0

private theorem paid0 : (∑ i∈Ico 397 398,runSpatial i)=1597206385 :=
  @append_run_cost 397 397 1 0 1597206385 (by decide) (by simp only [Ico_self,sum_empty]) word0

theorem checked_run_part13 : checkRuns 397 1=true := valid0

theorem paid_run_part13 : (∑ i∈Ico 397 398,runSpatial i)=1597206385 := paid0

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H851
