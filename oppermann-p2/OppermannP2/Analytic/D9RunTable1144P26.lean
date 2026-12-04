import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 427 4=true := by decide +kernel

private theorem checked0 : checkRuns 427 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 427 4=641280675 := by decide +kernel

private theorem valid0 : checkRuns 427 4=true := checked0

private theorem paid0 : (∑ i∈Ico 427 431,runSpatial i)=641280675 :=
  @append_run_cost 427 427 4 0 641280675 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 431 4=true := by decide +kernel

private theorem checked4 : checkRuns 431 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 431 4=696119260 := by decide +kernel

private theorem valid4 : checkRuns 427 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 427 435,runSpatial i)=1337399935 :=
  @append_run_cost 427 431 4 641280675 696119260 (by decide) paid0 word4

private theorem fast8 : fastRuns 435 4=true := by decide +kernel

private theorem checked8 : checkRuns 435 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 435 4=678554452 := by decide +kernel

private theorem valid8 : checkRuns 427 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 427 439,runSpatial i)=2015954387 :=
  @append_run_cost 427 435 4 1337399935 678554452 (by decide) paid4 word8

theorem checked_run_part26 : checkRuns 427 12=true := valid8

theorem paid_run_part26 : (∑ i∈Ico 427 439,runSpatial i)=2015954387 := paid8

#print axioms checked_run_part26
#print axioms paid_run_part26

end OppermannP2.D9Terminal.H1144
