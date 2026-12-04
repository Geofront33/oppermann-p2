import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 294 4=true := by decide +kernel

private theorem checked0 : checkRuns 294 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 294 4=1178043071 := by decide +kernel

private theorem valid0 : checkRuns 294 4=true := checked0

private theorem paid0 : (∑ i∈Ico 294 298,runSpatial i)=1178043071 :=
  @append_run_cost 294 294 4 0 1178043071 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 298 4=true := by decide +kernel

private theorem checked4 : checkRuns 298 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 298 4=1177031558 := by decide +kernel

private theorem valid4 : checkRuns 294 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 294 302,runSpatial i)=2355074629 :=
  @append_run_cost 294 298 4 1178043071 1177031558 (by decide) paid0 word4

private theorem fast8 : fastRuns 302 4=true := by decide +kernel

private theorem checked8 : checkRuns 302 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 302 4=1132613999 := by decide +kernel

private theorem valid8 : checkRuns 294 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 294 306,runSpatial i)=3487688628 :=
  @append_run_cost 294 302 4 2355074629 1132613999 (by decide) paid4 word8

theorem checked_run_part15 : checkRuns 294 12=true := valid8

theorem paid_run_part15 : (∑ i∈Ico 294 306,runSpatial i)=3487688628 := paid8

#print axioms checked_run_part15
#print axioms paid_run_part15

end OppermannP2.D9Terminal.H1131
