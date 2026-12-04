import OppermannP2.Analytic.D9RunTableFast972Wide

namespace OppermannP2.D9Terminal.H972Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 453 4=true := by decide +kernel

private theorem checked0 : checkRuns 453 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 453 4=8643362326 := by decide +kernel

private theorem valid0 : checkRuns 453 4=true := checked0

private theorem paid0 : (∑ i∈Ico 453 457,runSpatial i)=8643362326 :=
  @append_run_cost 453 453 4 0 8643362326 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 457 2=true := by decide +kernel

private theorem checked4 : checkRuns 457 2=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 457 2=5000823960 := by decide +kernel

private theorem valid4 : checkRuns 453 6=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 453 459,runSpatial i)=13644186286 :=
  @append_run_cost 453 457 2 8643362326 5000823960 (by decide) paid0 word4

theorem checked_run_part15 : checkRuns 453 6=true := valid4

theorem paid_run_part15 : (∑ i∈Ico 453 459,runSpatial i)=13644186286 := paid4

#print axioms checked_run_part15
#print axioms paid_run_part15

end OppermannP2.D9Terminal.H972Wide
