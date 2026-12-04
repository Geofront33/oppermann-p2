import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 474 4=true := by decide +kernel

private theorem checked0 : checkRuns 474 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 474 4=1216069079 := by decide +kernel

private theorem valid0 : checkRuns 474 4=true := checked0

private theorem paid0 : (∑ i∈Ico 474 478,runSpatial i)=1216069079 :=
  @append_run_cost 474 474 4 0 1216069079 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 478 4=true := by decide +kernel

private theorem checked4 : checkRuns 478 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 478 4=1199905402 := by decide +kernel

private theorem valid4 : checkRuns 474 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 474 482,runSpatial i)=2415974481 :=
  @append_run_cost 474 478 4 1216069079 1199905402 (by decide) paid0 word4

private theorem fast8 : fastRuns 482 4=true := by decide +kernel

private theorem checked8 : checkRuns 482 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 482 4=1184337309 := by decide +kernel

private theorem valid8 : checkRuns 474 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 474 486,runSpatial i)=3600311790 :=
  @append_run_cost 474 482 4 2415974481 1184337309 (by decide) paid4 word8

theorem checked_run_part30 : checkRuns 474 12=true := valid8

theorem paid_run_part30 : (∑ i∈Ico 474 486,runSpatial i)=3600311790 := paid8

#print axioms checked_run_part30
#print axioms paid_run_part30

end OppermannP2.D9Terminal.H1131
