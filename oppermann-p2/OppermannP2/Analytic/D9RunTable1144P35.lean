import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 535 4=true := by decide +kernel

private theorem checked0 : checkRuns 535 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 535 4=2926118191 := by decide +kernel

private theorem valid0 : checkRuns 535 4=true := checked0

private theorem paid0 : (∑ i∈Ico 535 539,runSpatial i)=2926118191 :=
  @append_run_cost 535 535 4 0 2926118191 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 539 4=true := by decide +kernel

private theorem checked4 : checkRuns 539 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 539 4=3948279957 := by decide +kernel

private theorem valid4 : checkRuns 535 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 535 543,runSpatial i)=6874398148 :=
  @append_run_cost 535 539 4 2926118191 3948279957 (by decide) paid0 word4

theorem checked_run_part35 : checkRuns 535 8=true := valid4

theorem paid_run_part35 : (∑ i∈Ico 535 543,runSpatial i)=6874398148 := paid4

#print axioms checked_run_part35
#print axioms paid_run_part35

end OppermannP2.D9Terminal.H1144
