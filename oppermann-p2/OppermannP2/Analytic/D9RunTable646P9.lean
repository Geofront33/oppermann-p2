import OppermannP2.Analytic.D9RunTableFast646

namespace OppermannP2.D9Terminal.H646

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 286 4=true := by decide +kernel

private theorem checked0 : checkRuns 286 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 286 4=3762830783 := by decide +kernel

private theorem valid0 : checkRuns 286 4=true := checked0

private theorem paid0 : (∑ i∈Ico 286 290,runSpatial i)=3762830783 :=
  @append_run_cost 286 286 4 0 3762830783 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 290 4=true := by decide +kernel

private theorem checked4 : checkRuns 290 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 290 4=4237483542 := by decide +kernel

private theorem valid4 : checkRuns 286 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 286 294,runSpatial i)=8000314325 :=
  @append_run_cost 286 290 4 3762830783 4237483542 (by decide) paid0 word4

theorem checked_run_part9 : checkRuns 286 8=true := valid4

theorem paid_run_part9 : (∑ i∈Ico 286 294,runSpatial i)=8000314325 := paid4

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H646
