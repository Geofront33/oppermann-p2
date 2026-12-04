import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 378 4=true := by decide +kernel

private theorem checked0 : checkRuns 378 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 378 4=695754028 := by decide +kernel

private theorem valid0 : checkRuns 378 4=true := checked0

private theorem paid0 : (∑ i∈Ico 378 382,runSpatial i)=695754028 :=
  @append_run_cost 378 378 4 0 695754028 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 382 4=true := by decide +kernel

private theorem checked4 : checkRuns 382 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 382 4=770571287 := by decide +kernel

private theorem valid4 : checkRuns 378 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 378 386,runSpatial i)=1466325315 :=
  @append_run_cost 378 382 4 695754028 770571287 (by decide) paid0 word4

private theorem fast8 : fastRuns 386 4=true := by decide +kernel

private theorem checked8 : checkRuns 386 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 386 4=840045959 := by decide +kernel

private theorem valid8 : checkRuns 378 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 378 390,runSpatial i)=2306371274 :=
  @append_run_cost 378 386 4 1466325315 840045959 (by decide) paid4 word8

theorem checked_run_part22 : checkRuns 378 12=true := valid8

theorem paid_run_part22 : (∑ i∈Ico 378 390,runSpatial i)=2306371274 := paid8

#print axioms checked_run_part22
#print axioms paid_run_part22

end OppermannP2.D9Terminal.H1131
