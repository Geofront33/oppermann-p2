import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 341 4=true := by decide +kernel

private theorem checked0 : checkRuns 341 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 341 4=856690685 := by decide +kernel

private theorem valid0 : checkRuns 341 4=true := checked0

private theorem paid0 : (∑ i∈Ico 341 345,runSpatial i)=856690685 :=
  @append_run_cost 341 341 4 0 856690685 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 345 4=true := by decide +kernel

private theorem checked4 : checkRuns 345 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 345 4=835366247 := by decide +kernel

private theorem valid4 : checkRuns 341 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 341 349,runSpatial i)=1692056932 :=
  @append_run_cost 341 345 4 856690685 835366247 (by decide) paid0 word4

private theorem fast8 : fastRuns 349 4=true := by decide +kernel

private theorem checked8 : checkRuns 349 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 349 4=786524415 := by decide +kernel

private theorem valid8 : checkRuns 341 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 341 353,runSpatial i)=2478581347 :=
  @append_run_cost 341 349 4 1692056932 786524415 (by decide) paid4 word8

theorem checked_run_part19 : checkRuns 341 12=true := valid8

theorem paid_run_part19 : (∑ i∈Ico 341 353,runSpatial i)=2478581347 := paid8

#print axioms checked_run_part19
#print axioms paid_run_part19

end OppermannP2.D9Terminal.H1119
