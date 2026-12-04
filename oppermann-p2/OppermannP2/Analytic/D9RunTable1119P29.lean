import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 461 4=true := by decide +kernel

private theorem checked0 : checkRuns 461 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 461 4=888736057 := by decide +kernel

private theorem valid0 : checkRuns 461 4=true := checked0

private theorem paid0 : (∑ i∈Ico 461 465,runSpatial i)=888736057 :=
  @append_run_cost 461 461 4 0 888736057 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 465 4=true := by decide +kernel

private theorem checked4 : checkRuns 465 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 465 4=1055410355 := by decide +kernel

private theorem valid4 : checkRuns 461 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 461 469,runSpatial i)=1944146412 :=
  @append_run_cost 461 465 4 888736057 1055410355 (by decide) paid0 word4

private theorem fast8 : fastRuns 469 4=true := by decide +kernel

private theorem checked8 : checkRuns 469 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 469 4=1218812495 := by decide +kernel

private theorem valid8 : checkRuns 461 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 461 473,runSpatial i)=3162958907 :=
  @append_run_cost 461 469 4 1944146412 1218812495 (by decide) paid4 word8

theorem checked_run_part29 : checkRuns 461 12=true := valid8

theorem paid_run_part29 : (∑ i∈Ico 461 473,runSpatial i)=3162958907 := paid8

#print axioms checked_run_part29
#print axioms paid_run_part29

end OppermannP2.D9Terminal.H1119
