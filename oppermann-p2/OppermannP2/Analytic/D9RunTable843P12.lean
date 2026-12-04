import OppermannP2.Analytic.D9RunTableFast843

namespace OppermannP2.D9Terminal.H843

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 373 4=true := by decide +kernel

private theorem checked0 : checkRuns 373 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 373 4=1686147790 := by decide +kernel

private theorem valid0 : checkRuns 373 4=true := checked0

private theorem paid0 : (∑ i∈Ico 373 377,runSpatial i)=1686147790 :=
  @append_run_cost 373 373 4 0 1686147790 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 377 4=true := by decide +kernel

private theorem checked4 : checkRuns 377 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 377 4=1814822682 := by decide +kernel

private theorem valid4 : checkRuns 373 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 373 381,runSpatial i)=3500970472 :=
  @append_run_cost 373 377 4 1686147790 1814822682 (by decide) paid0 word4

private theorem fast8 : fastRuns 381 4=true := by decide +kernel

private theorem checked8 : checkRuns 381 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 381 4=1814981261 := by decide +kernel

private theorem valid8 : checkRuns 373 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 373 385,runSpatial i)=5315951733 :=
  @append_run_cost 373 381 4 3500970472 1814981261 (by decide) paid4 word8

private theorem fast12 : fastRuns 385 4=true := by decide +kernel

private theorem checked12 : checkRuns 385 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 385 4=2527574286 := by decide +kernel

private theorem valid12 : checkRuns 373 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 373 389,runSpatial i)=7843526019 :=
  @append_run_cost 373 385 4 5315951733 2527574286 (by decide) paid8 word12

private theorem fast16 : fastRuns 389 4=true := by decide +kernel

private theorem checked16 : checkRuns 389 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 389 4=2343570758 := by decide +kernel

private theorem valid16 : checkRuns 373 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 373 393,runSpatial i)=10187096777 :=
  @append_run_cost 373 389 4 7843526019 2343570758 (by decide) paid12 word16

theorem checked_run_part12 : checkRuns 373 20=true := valid16

theorem paid_run_part12 : (∑ i∈Ico 373 393,runSpatial i)=10187096777 := paid16

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H843
