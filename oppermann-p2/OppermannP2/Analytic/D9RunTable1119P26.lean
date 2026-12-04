import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 425 4=true := by decide +kernel

private theorem checked0 : checkRuns 425 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 425 4=773435752 := by decide +kernel

private theorem valid0 : checkRuns 425 4=true := checked0

private theorem paid0 : (∑ i∈Ico 425 429,runSpatial i)=773435752 :=
  @append_run_cost 425 425 4 0 773435752 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 429 4=true := by decide +kernel

private theorem checked4 : checkRuns 429 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 429 4=731924929 := by decide +kernel

private theorem valid4 : checkRuns 425 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 425 433,runSpatial i)=1505360681 :=
  @append_run_cost 425 429 4 773435752 731924929 (by decide) paid0 word4

private theorem fast8 : fastRuns 433 4=true := by decide +kernel

private theorem checked8 : checkRuns 433 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 433 4=633456282 := by decide +kernel

private theorem valid8 : checkRuns 425 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 425 437,runSpatial i)=2138816963 :=
  @append_run_cost 425 433 4 1505360681 633456282 (by decide) paid4 word8

theorem checked_run_part26 : checkRuns 425 12=true := valid8

theorem paid_run_part26 : (∑ i∈Ico 425 437,runSpatial i)=2138816963 := paid8

#print axioms checked_run_part26
#print axioms paid_run_part26

end OppermannP2.D9Terminal.H1119
