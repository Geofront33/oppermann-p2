import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 282 4=true := by decide +kernel

private theorem checked0 : checkRuns 282 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 282 4=1062822339 := by decide +kernel

private theorem valid0 : checkRuns 282 4=true := checked0

private theorem paid0 : (∑ i∈Ico 282 286,runSpatial i)=1062822339 :=
  @append_run_cost 282 282 4 0 1062822339 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 286 4=true := by decide +kernel

private theorem checked4 : checkRuns 286 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 286 4=1061904728 := by decide +kernel

private theorem valid4 : checkRuns 282 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 282 290,runSpatial i)=2124727067 :=
  @append_run_cost 282 286 4 1062822339 1061904728 (by decide) paid0 word4

private theorem fast8 : fastRuns 290 4=true := by decide +kernel

private theorem checked8 : checkRuns 290 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 290 4=1058778455 := by decide +kernel

private theorem valid8 : checkRuns 282 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 282 294,runSpatial i)=3183505522 :=
  @append_run_cost 282 290 4 2124727067 1058778455 (by decide) paid4 word8

theorem checked_run_part14 : checkRuns 282 12=true := valid8

theorem paid_run_part14 : (∑ i∈Ico 282 294,runSpatial i)=3183505522 := paid8

#print axioms checked_run_part14
#print axioms paid_run_part14

end OppermannP2.D9Terminal.H1131
