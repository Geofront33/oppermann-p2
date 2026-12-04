import OppermannP2.Analytic.D9RunTableFast648

namespace OppermannP2.D9Terminal.H648

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 286 4=true := by decide +kernel

private theorem checked0 : checkRuns 286 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 286 4=4390639725 := by decide +kernel

private theorem valid0 : checkRuns 286 4=true := checked0

private theorem paid0 : (∑ i∈Ico 286 290,runSpatial i)=4390639725 :=
  @append_run_cost 286 286 4 0 4390639725 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 290 4=true := by decide +kernel

private theorem checked4 : checkRuns 290 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 290 4=4728383264 := by decide +kernel

private theorem valid4 : checkRuns 286 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 286 294,runSpatial i)=9119022989 :=
  @append_run_cost 286 290 4 4390639725 4728383264 (by decide) paid0 word4

private theorem fast8 : fastRuns 294 2=true := by decide +kernel

private theorem checked8 : checkRuns 294 2=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 294 2=2807019748 := by decide +kernel

private theorem valid8 : checkRuns 286 10=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 286 296,runSpatial i)=11926042737 :=
  @append_run_cost 286 294 2 9119022989 2807019748 (by decide) paid4 word8

theorem checked_run_part9 : checkRuns 286 10=true := valid8

theorem paid_run_part9 : (∑ i∈Ico 286 296,runSpatial i)=11926042737 := paid8

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H648
