import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 450 4=true := by decide +kernel

private theorem checked0 : checkRuns 450 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 450 4=628278582 := by decide +kernel

private theorem valid0 : checkRuns 450 4=true := checked0

private theorem paid0 : (∑ i∈Ico 450 454,runSpatial i)=628278582 :=
  @append_run_cost 450 450 4 0 628278582 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 454 4=true := by decide +kernel

private theorem checked4 : checkRuns 454 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 454 4=694797613 := by decide +kernel

private theorem valid4 : checkRuns 450 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 450 458,runSpatial i)=1323076195 :=
  @append_run_cost 450 454 4 628278582 694797613 (by decide) paid0 word4

private theorem fast8 : fastRuns 458 4=true := by decide +kernel

private theorem checked8 : checkRuns 458 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 458 4=895183684 := by decide +kernel

private theorem valid8 : checkRuns 450 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 450 462,runSpatial i)=2218259879 :=
  @append_run_cost 450 458 4 1323076195 895183684 (by decide) paid4 word8

theorem checked_run_part28 : checkRuns 450 12=true := valid8

theorem paid_run_part28 : (∑ i∈Ico 450 462,runSpatial i)=2218259879 := paid8

#print axioms checked_run_part28
#print axioms paid_run_part28

end OppermannP2.D9Terminal.H1131
