import OppermannP2.Analytic.D9RunTableFast987Wide

namespace OppermannP2.D9Terminal.H987Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 453 4=true := by decide +kernel

private theorem checked0 : checkRuns 453 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 453 4=8444543468 := by decide +kernel

private theorem valid0 : checkRuns 453 4=true := checked0

private theorem paid0 : (∑ i∈Ico 453 457,runSpatial i)=8444543468 :=
  @append_run_cost 453 453 4 0 8444543468 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 457 4=true := by decide +kernel

private theorem checked4 : checkRuns 457 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 457 4=7919532732 := by decide +kernel

private theorem valid4 : checkRuns 453 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 453 461,runSpatial i)=16364076200 :=
  @append_run_cost 453 457 4 8444543468 7919532732 (by decide) paid0 word4

private theorem fast8 : fastRuns 461 4=true := by decide +kernel

private theorem checked8 : checkRuns 461 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 461 4=9930780065 := by decide +kernel

private theorem valid8 : checkRuns 453 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 453 465,runSpatial i)=26294856265 :=
  @append_run_cost 453 461 4 16364076200 9930780065 (by decide) paid4 word8

private theorem fast12 : fastRuns 465 1=true := by decide +kernel

private theorem checked12 : checkRuns 465 1=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 465 1=2904588893 := by decide +kernel

private theorem valid12 : checkRuns 453 13=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 453 466,runSpatial i)=29199445158 :=
  @append_run_cost 453 465 1 26294856265 2904588893 (by decide) paid8 word12

theorem checked_run_part15 : checkRuns 453 13=true := valid12

theorem paid_run_part15 : (∑ i∈Ico 453 466,runSpatial i)=29199445158 := paid12

#print axioms checked_run_part15
#print axioms paid_run_part15

end OppermannP2.D9Terminal.H987Wide
