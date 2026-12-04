import OppermannP2.Analytic.D9RunTableFast824

namespace OppermannP2.D9Terminal.H824

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 371 4=true := by decide +kernel

private theorem checked0 : checkRuns 371 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 371 4=3475525630 := by decide +kernel

private theorem valid0 : checkRuns 371 4=true := checked0

private theorem paid0 : (∑ i∈Ico 371 375,runSpatial i)=3475525630 :=
  @append_run_cost 371 371 4 0 3475525630 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 375 4=true := by decide +kernel

private theorem checked4 : checkRuns 375 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 375 4=4487203097 := by decide +kernel

private theorem valid4 : checkRuns 371 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 371 379,runSpatial i)=7962728727 :=
  @append_run_cost 371 375 4 3475525630 4487203097 (by decide) paid0 word4

private theorem fast8 : fastRuns 379 4=true := by decide +kernel

private theorem checked8 : checkRuns 379 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 379 4=4673957482 := by decide +kernel

private theorem valid8 : checkRuns 371 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 371 383,runSpatial i)=12636686209 :=
  @append_run_cost 371 379 4 7962728727 4673957482 (by decide) paid4 word8

theorem checked_run_part12 : checkRuns 371 12=true := valid8

theorem paid_run_part12 : (∑ i∈Ico 371 383,runSpatial i)=12636686209 := paid8

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H824
