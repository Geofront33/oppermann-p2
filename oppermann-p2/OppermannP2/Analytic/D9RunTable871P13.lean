import OppermannP2.Analytic.D9RunTableFast871

namespace OppermannP2.D9Terminal.H871

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 397 4=true := by decide +kernel

private theorem checked0 : checkRuns 397 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 397 4=6798211742 := by decide +kernel

private theorem valid0 : checkRuns 397 4=true := checked0

private theorem paid0 : (∑ i∈Ico 397 401,runSpatial i)=6798211742 :=
  @append_run_cost 397 397 4 0 6798211742 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 401 4=true := by decide +kernel

private theorem checked4 : checkRuns 401 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 401 4=8163287833 := by decide +kernel

private theorem valid4 : checkRuns 397 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 397 405,runSpatial i)=14961499575 :=
  @append_run_cost 397 401 4 6798211742 8163287833 (by decide) paid0 word4

private theorem fast8 : fastRuns 405 4=true := by decide +kernel

private theorem checked8 : checkRuns 405 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 405 4=9521351967 := by decide +kernel

private theorem valid8 : checkRuns 397 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 397 409,runSpatial i)=24482851542 :=
  @append_run_cost 397 405 4 14961499575 9521351967 (by decide) paid4 word8

theorem checked_run_part13 : checkRuns 397 12=true := valid8

theorem paid_run_part13 : (∑ i∈Ico 397 409,runSpatial i)=24482851542 := paid8

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H871
