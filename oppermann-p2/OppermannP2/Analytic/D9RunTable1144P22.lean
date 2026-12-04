import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 379 4=true := by decide +kernel

private theorem checked0 : checkRuns 379 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 379 4=718577231 := by decide +kernel

private theorem valid0 : checkRuns 379 4=true := checked0

private theorem paid0 : (∑ i∈Ico 379 383,runSpatial i)=718577231 :=
  @append_run_cost 379 379 4 0 718577231 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 383 4=true := by decide +kernel

private theorem checked4 : checkRuns 383 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 383 4=697680708 := by decide +kernel

private theorem valid4 : checkRuns 379 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 379 387,runSpatial i)=1416257939 :=
  @append_run_cost 379 383 4 718577231 697680708 (by decide) paid0 word4

private theorem fast8 : fastRuns 387 4=true := by decide +kernel

private theorem checked8 : checkRuns 387 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 387 4=751664674 := by decide +kernel

private theorem valid8 : checkRuns 379 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 379 391,runSpatial i)=2167922613 :=
  @append_run_cost 379 387 4 1416257939 751664674 (by decide) paid4 word8

theorem checked_run_part22 : checkRuns 379 12=true := valid8

theorem paid_run_part22 : (∑ i∈Ico 379 391,runSpatial i)=2167922613 := paid8

#print axioms checked_run_part22
#print axioms paid_run_part22

end OppermannP2.D9Terminal.H1144
