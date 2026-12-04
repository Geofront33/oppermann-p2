import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 522 4=true := by decide +kernel

private theorem checked0 : checkRuns 522 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 522 4=2537379483 := by decide +kernel

private theorem valid0 : checkRuns 522 4=true := checked0

private theorem paid0 : (∑ i∈Ico 522 526,runSpatial i)=2537379483 :=
  @append_run_cost 522 522 4 0 2537379483 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 526 4=true := by decide +kernel

private theorem checked4 : checkRuns 526 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 526 4=2950354558 := by decide +kernel

private theorem valid4 : checkRuns 522 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 522 530,runSpatial i)=5487734041 :=
  @append_run_cost 522 526 4 2537379483 2950354558 (by decide) paid0 word4

private theorem fast8 : fastRuns 530 4=true := by decide +kernel

private theorem checked8 : checkRuns 530 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 530 4=3228294256 := by decide +kernel

private theorem valid8 : checkRuns 522 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 522 534,runSpatial i)=8716028297 :=
  @append_run_cost 522 530 4 5487734041 3228294256 (by decide) paid4 word8

theorem checked_run_part34 : checkRuns 522 12=true := valid8

theorem paid_run_part34 : (∑ i∈Ico 522 534,runSpatial i)=8716028297 := paid8

#print axioms checked_run_part34
#print axioms paid_run_part34

end OppermannP2.D9Terminal.H1131
