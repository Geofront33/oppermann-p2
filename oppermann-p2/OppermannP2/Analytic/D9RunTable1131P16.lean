import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 306 4=true := by decide +kernel

private theorem checked0 : checkRuns 306 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 306 4=964195322 := by decide +kernel

private theorem valid0 : checkRuns 306 4=true := checked0

private theorem paid0 : (∑ i∈Ico 306 310,runSpatial i)=964195322 :=
  @append_run_cost 306 306 4 0 964195322 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 310 4=true := by decide +kernel

private theorem checked4 : checkRuns 310 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 310 4=938197436 := by decide +kernel

private theorem valid4 : checkRuns 306 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 306 314,runSpatial i)=1902392758 :=
  @append_run_cost 306 310 4 964195322 938197436 (by decide) paid0 word4

private theorem fast8 : fastRuns 314 4=true := by decide +kernel

private theorem checked8 : checkRuns 314 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 314 4=896558158 := by decide +kernel

private theorem valid8 : checkRuns 306 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 306 318,runSpatial i)=2798950916 :=
  @append_run_cost 306 314 4 1902392758 896558158 (by decide) paid4 word8

theorem checked_run_part16 : checkRuns 306 12=true := valid8

theorem paid_run_part16 : (∑ i∈Ico 306 318,runSpatial i)=2798950916 := paid8

#print axioms checked_run_part16
#print axioms paid_run_part16

end OppermannP2.D9Terminal.H1131
