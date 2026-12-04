import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 391 4=true := by decide +kernel

private theorem checked0 : checkRuns 391 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 391 4=739620164 := by decide +kernel

private theorem valid0 : checkRuns 391 4=true := checked0

private theorem paid0 : (∑ i∈Ico 391 395,runSpatial i)=739620164 :=
  @append_run_cost 391 391 4 0 739620164 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 395 4=true := by decide +kernel

private theorem checked4 : checkRuns 395 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 395 4=799582498 := by decide +kernel

private theorem valid4 : checkRuns 391 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 391 399,runSpatial i)=1539202662 :=
  @append_run_cost 391 395 4 739620164 799582498 (by decide) paid0 word4

private theorem fast8 : fastRuns 399 4=true := by decide +kernel

private theorem checked8 : checkRuns 399 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 399 4=777356606 := by decide +kernel

private theorem valid8 : checkRuns 391 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 391 403,runSpatial i)=2316559268 :=
  @append_run_cost 391 399 4 1539202662 777356606 (by decide) paid4 word8

theorem checked_run_part23 : checkRuns 391 12=true := valid8

theorem paid_run_part23 : (∑ i∈Ico 391 403,runSpatial i)=2316559268 := paid8

#print axioms checked_run_part23
#print axioms paid_run_part23

end OppermannP2.D9Terminal.H1144
