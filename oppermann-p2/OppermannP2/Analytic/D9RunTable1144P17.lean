import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 319 4=true := by decide +kernel

private theorem checked0 : checkRuns 319 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 319 4=758982514 := by decide +kernel

private theorem valid0 : checkRuns 319 4=true := checked0

private theorem paid0 : (∑ i∈Ico 319 323,runSpatial i)=758982514 :=
  @append_run_cost 319 319 4 0 758982514 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 323 4=true := by decide +kernel

private theorem checked4 : checkRuns 323 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 323 4=858637479 := by decide +kernel

private theorem valid4 : checkRuns 319 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 319 327,runSpatial i)=1617619993 :=
  @append_run_cost 319 323 4 758982514 858637479 (by decide) paid0 word4

private theorem fast8 : fastRuns 327 4=true := by decide +kernel

private theorem checked8 : checkRuns 327 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 327 4=926800383 := by decide +kernel

private theorem valid8 : checkRuns 319 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 319 331,runSpatial i)=2544420376 :=
  @append_run_cost 319 327 4 1617619993 926800383 (by decide) paid4 word8

theorem checked_run_part17 : checkRuns 319 12=true := valid8

theorem paid_run_part17 : (∑ i∈Ico 319 331,runSpatial i)=2544420376 := paid8

#print axioms checked_run_part17
#print axioms paid_run_part17

end OppermannP2.D9Terminal.H1144
