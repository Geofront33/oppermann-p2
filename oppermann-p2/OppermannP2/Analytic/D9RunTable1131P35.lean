import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 534 3=true := by decide +kernel

private theorem checked0 : checkRuns 534 3=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 534 3=2947268624 := by decide +kernel

private theorem valid0 : checkRuns 534 3=true := checked0

private theorem paid0 : (∑ i∈Ico 534 537,runSpatial i)=2947268624 :=
  @append_run_cost 534 534 3 0 2947268624 (by decide) (by simp only [Ico_self,sum_empty]) word0

theorem checked_run_part35 : checkRuns 534 3=true := valid0

theorem paid_run_part35 : (∑ i∈Ico 534 537,runSpatial i)=2947268624 := paid0

#print axioms checked_run_part35
#print axioms paid_run_part35

end OppermannP2.D9Terminal.H1131
