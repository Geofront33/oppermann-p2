import OppermannP2.Analytic.D9RunTableFast1026Wide

namespace OppermannP2.D9Terminal.H1026Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 477 4=true := by decide +kernel

private theorem checked0 : checkRuns 477 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 477 4=5038798189 := by decide +kernel

private theorem valid0 : checkRuns 477 4=true := checked0

private theorem paid0 : (∑ i∈Ico 477 481,runSpatial i)=5038798189 :=
  @append_run_cost 477 477 4 0 5038798189 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 481 4=true := by decide +kernel

private theorem checked4 : checkRuns 481 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 481 4=7871794047 := by decide +kernel

private theorem valid4 : checkRuns 477 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 477 485,runSpatial i)=12910592236 :=
  @append_run_cost 477 481 4 5038798189 7871794047 (by decide) paid0 word4

private theorem fast8 : fastRuns 485 1=true := by decide +kernel

private theorem checked8 : checkRuns 485 1=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 485 1=1848690236 := by decide +kernel

private theorem valid8 : checkRuns 477 9=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 477 486,runSpatial i)=14759282472 :=
  @append_run_cost 477 485 1 12910592236 1848690236 (by decide) paid4 word8

theorem checked_run_part16 : checkRuns 477 9=true := valid8

theorem paid_run_part16 : (∑ i∈Ico 477 486,runSpatial i)=14759282472 := paid8

#print axioms checked_run_part16
#print axioms paid_run_part16

end OppermannP2.D9Terminal.H1026Wide
