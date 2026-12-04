import OppermannP2.Analytic.D9RunTableFast697

namespace OppermannP2.D9Terminal.H697

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 310 4=true := by decide +kernel

private theorem checked0 : checkRuns 310 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 310 4=5834940275 := by decide +kernel

private theorem valid0 : checkRuns 310 4=true := checked0

private theorem paid0 : (∑ i∈Ico 310 314,runSpatial i)=5834940275 :=
  @append_run_cost 310 310 4 0 5834940275 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 314 4=true := by decide +kernel

private theorem checked4 : checkRuns 314 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 314 4=7008589893 := by decide +kernel

private theorem valid4 : checkRuns 310 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 310 318,runSpatial i)=12843530168 :=
  @append_run_cost 310 314 4 5834940275 7008589893 (by decide) paid0 word4

private theorem fast8 : fastRuns 318 4=true := by decide +kernel

private theorem checked8 : checkRuns 318 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 318 4=7721572468 := by decide +kernel

private theorem valid8 : checkRuns 310 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 310 322,runSpatial i)=20565102636 :=
  @append_run_cost 310 318 4 12843530168 7721572468 (by decide) paid4 word8

theorem checked_run_part10 : checkRuns 310 12=true := valid8

theorem paid_run_part10 : (∑ i∈Ico 310 322,runSpatial i)=20565102636 := paid8

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H697
