import OppermannP2.Analytic.D9RunTableFast770

namespace OppermannP2.D9Terminal.H770

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 347 4=true := by decide +kernel

private theorem checked0 : checkRuns 347 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 347 4=6556866519 := by decide +kernel

private theorem valid0 : checkRuns 347 4=true := checked0

private theorem paid0 : (∑ i∈Ico 347 351,runSpatial i)=6556866519 :=
  @append_run_cost 347 347 4 0 6556866519 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 351 4=true := by decide +kernel

private theorem checked4 : checkRuns 351 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 351 4=7543255942 := by decide +kernel

private theorem valid4 : checkRuns 347 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 347 355,runSpatial i)=14100122461 :=
  @append_run_cost 347 351 4 6556866519 7543255942 (by decide) paid0 word4

private theorem fast8 : fastRuns 355 2=true := by decide +kernel

private theorem checked8 : checkRuns 355 2=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 355 2=3648069285 := by decide +kernel

private theorem valid8 : checkRuns 347 10=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 347 357,runSpatial i)=17748191746 :=
  @append_run_cost 347 355 2 14100122461 3648069285 (by decide) paid4 word8

theorem checked_run_part11 : checkRuns 347 10=true := valid8

theorem paid_run_part11 : (∑ i∈Ico 347 357,runSpatial i)=17748191746 := paid8

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H770
