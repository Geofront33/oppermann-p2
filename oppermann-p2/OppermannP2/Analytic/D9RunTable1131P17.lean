import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 318 4=true := by decide +kernel

private theorem checked0 : checkRuns 318 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 318 4=857184411 := by decide +kernel

private theorem valid0 : checkRuns 318 4=true := checked0

private theorem paid0 : (∑ i∈Ico 318 322,runSpatial i)=857184411 :=
  @append_run_cost 318 318 4 0 857184411 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 322 4=true := by decide +kernel

private theorem checked4 : checkRuns 322 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 322 4=951895461 := by decide +kernel

private theorem valid4 : checkRuns 318 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 318 326,runSpatial i)=1809079872 :=
  @append_run_cost 318 322 4 857184411 951895461 (by decide) paid0 word4

private theorem fast8 : fastRuns 326 4=true := by decide +kernel

private theorem checked8 : checkRuns 326 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 326 4=907454513 := by decide +kernel

private theorem valid8 : checkRuns 318 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 318 330,runSpatial i)=2716534385 :=
  @append_run_cost 318 326 4 1809079872 907454513 (by decide) paid4 word8

theorem checked_run_part17 : checkRuns 318 12=true := valid8

theorem paid_run_part17 : (∑ i∈Ico 318 330,runSpatial i)=2716534385 := paid8

#print axioms checked_run_part17
#print axioms paid_run_part17

end OppermannP2.D9Terminal.H1131
