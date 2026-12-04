import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 449 4=true := by decide +kernel

private theorem checked0 : checkRuns 449 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 449 4=705884895 := by decide +kernel

private theorem valid0 : checkRuns 449 4=true := checked0

private theorem paid0 : (∑ i∈Ico 449 453,runSpatial i)=705884895 :=
  @append_run_cost 449 449 4 0 705884895 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 453 4=true := by decide +kernel

private theorem checked4 : checkRuns 453 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 453 4=896583676 := by decide +kernel

private theorem valid4 : checkRuns 449 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 449 457,runSpatial i)=1602468571 :=
  @append_run_cost 449 453 4 705884895 896583676 (by decide) paid0 word4

private theorem fast8 : fastRuns 457 4=true := by decide +kernel

private theorem checked8 : checkRuns 457 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 457 4=904234453 := by decide +kernel

private theorem valid8 : checkRuns 449 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 449 461,runSpatial i)=2506703024 :=
  @append_run_cost 449 457 4 1602468571 904234453 (by decide) paid4 word8

theorem checked_run_part28 : checkRuns 449 12=true := valid8

theorem paid_run_part28 : (∑ i∈Ico 449 461,runSpatial i)=2506703024 := paid8

#print axioms checked_run_part28
#print axioms paid_run_part28

end OppermannP2.D9Terminal.H1119
