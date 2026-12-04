import OppermannP2.Analytic.D9RunTableFast689

namespace OppermannP2.D9Terminal.H689

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 310 4=true := by decide +kernel

private theorem checked0 : checkRuns 310 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 310 4=6897115770 := by decide +kernel

private theorem valid0 : checkRuns 310 4=true := checked0

private theorem paid0 : (∑ i∈Ico 310 314,runSpatial i)=6897115770 :=
  @append_run_cost 310 310 4 0 6897115770 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 314 3=true := by decide +kernel

private theorem checked4 : checkRuns 314 3=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 314 3=5756875718 := by decide +kernel

private theorem valid4 : checkRuns 310 7=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 310 317,runSpatial i)=12653991488 :=
  @append_run_cost 310 314 3 6897115770 5756875718 (by decide) paid0 word4

theorem checked_run_part10 : checkRuns 310 7=true := valid4

theorem paid_run_part10 : (∑ i∈Ico 310 317,runSpatial i)=12653991488 := paid4

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H689
