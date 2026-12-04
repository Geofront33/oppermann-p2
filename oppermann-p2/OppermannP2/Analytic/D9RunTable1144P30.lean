import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 475 4=true := by decide +kernel

private theorem checked0 : checkRuns 475 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 475 4=872642266 := by decide +kernel

private theorem valid0 : checkRuns 475 4=true := checked0

private theorem paid0 : (∑ i∈Ico 475 479,runSpatial i)=872642266 :=
  @append_run_cost 475 475 4 0 872642266 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 479 4=true := by decide +kernel

private theorem checked4 : checkRuns 479 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 479 4=1123584138 := by decide +kernel

private theorem valid4 : checkRuns 475 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 475 483,runSpatial i)=1996226404 :=
  @append_run_cost 475 479 4 872642266 1123584138 (by decide) paid0 word4

private theorem fast8 : fastRuns 483 4=true := by decide +kernel

private theorem checked8 : checkRuns 483 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 483 4=1197280197 := by decide +kernel

private theorem valid8 : checkRuns 475 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 475 487,runSpatial i)=3193506601 :=
  @append_run_cost 475 483 4 1996226404 1197280197 (by decide) paid4 word8

theorem checked_run_part30 : checkRuns 475 12=true := valid8

theorem paid_run_part30 : (∑ i∈Ico 475 487,runSpatial i)=3193506601 := paid8

#print axioms checked_run_part30
#print axioms paid_run_part30

end OppermannP2.D9Terminal.H1144
