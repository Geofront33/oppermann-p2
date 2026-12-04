import OppermannP2.Analytic.D9RunTableFast647

namespace OppermannP2.D9Terminal.H647

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 286 4=true := by decide +kernel

private theorem checked0 : checkRuns 286 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 286 4=3454613270 := by decide +kernel

private theorem valid0 : checkRuns 286 4=true := checked0

private theorem paid0 : (∑ i∈Ico 286 290,runSpatial i)=3454613270 :=
  @append_run_cost 286 286 4 0 3454613270 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 290 4=true := by decide +kernel

private theorem checked4 : checkRuns 290 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 290 4=4277899640 := by decide +kernel

private theorem valid4 : checkRuns 286 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 286 294,runSpatial i)=7732512910 :=
  @append_run_cost 286 290 4 3454613270 4277899640 (by decide) paid0 word4

private theorem fast8 : fastRuns 294 1=true := by decide +kernel

private theorem checked8 : checkRuns 294 1=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 294 1=962401655 := by decide +kernel

private theorem valid8 : checkRuns 286 9=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 286 295,runSpatial i)=8694914565 :=
  @append_run_cost 286 294 1 7732512910 962401655 (by decide) paid4 word8

theorem checked_run_part9 : checkRuns 286 9=true := valid8

theorem paid_run_part9 : (∑ i∈Ico 286 295,runSpatial i)=8694914565 := paid8

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H647
