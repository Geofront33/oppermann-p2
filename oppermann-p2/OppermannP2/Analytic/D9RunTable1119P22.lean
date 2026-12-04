import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 377 4=true := by decide +kernel

private theorem checked0 : checkRuns 377 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 377 4=780635152 := by decide +kernel

private theorem valid0 : checkRuns 377 4=true := checked0

private theorem paid0 : (∑ i∈Ico 377 381,runSpatial i)=780635152 :=
  @append_run_cost 377 377 4 0 780635152 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 381 4=true := by decide +kernel

private theorem checked4 : checkRuns 381 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 381 4=849652838 := by decide +kernel

private theorem valid4 : checkRuns 377 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 377 385,runSpatial i)=1630287990 :=
  @append_run_cost 377 381 4 780635152 849652838 (by decide) paid0 word4

private theorem fast8 : fastRuns 385 4=true := by decide +kernel

private theorem checked8 : checkRuns 385 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 385 4=819625464 := by decide +kernel

private theorem valid8 : checkRuns 377 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 377 389,runSpatial i)=2449913454 :=
  @append_run_cost 377 385 4 1630287990 819625464 (by decide) paid4 word8

theorem checked_run_part22 : checkRuns 377 12=true := valid8

theorem paid_run_part22 : (∑ i∈Ico 377 389,runSpatial i)=2449913454 := paid8

#print axioms checked_run_part22
#print axioms paid_run_part22

end OppermannP2.D9Terminal.H1119
