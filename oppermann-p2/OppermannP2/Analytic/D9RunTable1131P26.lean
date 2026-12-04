import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 426 4=true := by decide +kernel

private theorem checked0 : checkRuns 426 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 426 4=703011752 := by decide +kernel

private theorem valid0 : checkRuns 426 4=true := checked0

private theorem paid0 : (∑ i∈Ico 426 430,runSpatial i)=703011752 :=
  @append_run_cost 426 426 4 0 703011752 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 430 4=true := by decide +kernel

private theorem checked4 : checkRuns 430 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 430 4=776290348 := by decide +kernel

private theorem valid4 : checkRuns 426 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 426 434,runSpatial i)=1479302100 :=
  @append_run_cost 426 430 4 703011752 776290348 (by decide) paid0 word4

private theorem fast8 : fastRuns 434 4=true := by decide +kernel

private theorem checked8 : checkRuns 434 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 434 4=625157401 := by decide +kernel

private theorem valid8 : checkRuns 426 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 426 438,runSpatial i)=2104459501 :=
  @append_run_cost 426 434 4 1479302100 625157401 (by decide) paid4 word8

theorem checked_run_part26 : checkRuns 426 12=true := valid8

theorem paid_run_part26 : (∑ i∈Ico 426 438,runSpatial i)=2104459501 := paid8

#print axioms checked_run_part26
#print axioms paid_run_part26

end OppermannP2.D9Terminal.H1131
