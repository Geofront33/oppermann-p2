import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 451 4=true := by decide +kernel

private theorem checked0 : checkRuns 451 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 451 4=634656044 := by decide +kernel

private theorem valid0 : checkRuns 451 4=true := checked0

private theorem paid0 : (∑ i∈Ico 451 455,runSpatial i)=634656044 :=
  @append_run_cost 451 451 4 0 634656044 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 455 4=true := by decide +kernel

private theorem checked4 : checkRuns 455 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 455 4=621173831 := by decide +kernel

private theorem valid4 : checkRuns 451 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 451 459,runSpatial i)=1255829875 :=
  @append_run_cost 451 455 4 634656044 621173831 (by decide) paid0 word4

private theorem fast8 : fastRuns 459 4=true := by decide +kernel

private theorem checked8 : checkRuns 459 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 459 4=688924383 := by decide +kernel

private theorem valid8 : checkRuns 451 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 451 463,runSpatial i)=1944754258 :=
  @append_run_cost 451 459 4 1255829875 688924383 (by decide) paid4 word8

theorem checked_run_part28 : checkRuns 451 12=true := valid8

theorem paid_run_part28 : (∑ i∈Ico 451 463,runSpatial i)=1944754258 := paid8

#print axioms checked_run_part28
#print axioms paid_run_part28

end OppermannP2.D9Terminal.H1144
