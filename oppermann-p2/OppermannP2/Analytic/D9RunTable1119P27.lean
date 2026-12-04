import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 437 4=true := by decide +kernel

private theorem checked0 : checkRuns 437 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 437 4=678500614 := by decide +kernel

private theorem valid0 : checkRuns 437 4=true := checked0

private theorem paid0 : (∑ i∈Ico 437 441,runSpatial i)=678500614 :=
  @append_run_cost 437 437 4 0 678500614 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 441 4=true := by decide +kernel

private theorem checked4 : checkRuns 441 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 441 4=657759468 := by decide +kernel

private theorem valid4 : checkRuns 437 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 437 445,runSpatial i)=1336260082 :=
  @append_run_cost 437 441 4 678500614 657759468 (by decide) paid0 word4

private theorem fast8 : fastRuns 445 4=true := by decide +kernel

private theorem checked8 : checkRuns 445 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 445 4=627282467 := by decide +kernel

private theorem valid8 : checkRuns 437 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 437 449,runSpatial i)=1963542549 :=
  @append_run_cost 437 445 4 1336260082 627282467 (by decide) paid4 word8

theorem checked_run_part27 : checkRuns 437 12=true := valid8

theorem paid_run_part27 : (∑ i∈Ico 437 449,runSpatial i)=1963542549 := paid8

#print axioms checked_run_part27
#print axioms paid_run_part27

end OppermannP2.D9Terminal.H1119
