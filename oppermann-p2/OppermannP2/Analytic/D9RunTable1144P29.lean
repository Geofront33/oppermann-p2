import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 463 4=true := by decide +kernel

private theorem checked0 : checkRuns 463 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 463 4=890109328 := by decide +kernel

private theorem valid0 : checkRuns 463 4=true := checked0

private theorem paid0 : (∑ i∈Ico 463 467,runSpatial i)=890109328 :=
  @append_run_cost 463 463 4 0 890109328 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 467 4=true := by decide +kernel

private theorem checked4 : checkRuns 467 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 467 4=898157518 := by decide +kernel

private theorem valid4 : checkRuns 463 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 463 471,runSpatial i)=1788266846 :=
  @append_run_cost 463 467 4 890109328 898157518 (by decide) paid0 word4

private theorem fast8 : fastRuns 471 4=true := by decide +kernel

private theorem checked8 : checkRuns 471 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 471 4=882852879 := by decide +kernel

private theorem valid8 : checkRuns 463 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 463 475,runSpatial i)=2671119725 :=
  @append_run_cost 463 471 4 1788266846 882852879 (by decide) paid4 word8

theorem checked_run_part29 : checkRuns 463 12=true := valid8

theorem paid_run_part29 : (∑ i∈Ico 463 475,runSpatial i)=2671119725 := paid8

#print axioms checked_run_part29
#print axioms paid_run_part29

end OppermannP2.D9Terminal.H1144
