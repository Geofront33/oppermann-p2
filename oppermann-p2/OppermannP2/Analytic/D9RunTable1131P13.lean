import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 270 4=true := by decide +kernel

private theorem checked0 : checkRuns 270 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 270 4=1044475716 := by decide +kernel

private theorem valid0 : checkRuns 270 4=true := checked0

private theorem paid0 : (∑ i∈Ico 270 274,runSpatial i)=1044475716 :=
  @append_run_cost 270 270 4 0 1044475716 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 274 4=true := by decide +kernel

private theorem checked4 : checkRuns 274 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 274 4=1068683152 := by decide +kernel

private theorem valid4 : checkRuns 270 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 270 278,runSpatial i)=2113158868 :=
  @append_run_cost 270 274 4 1044475716 1068683152 (by decide) paid0 word4

private theorem fast8 : fastRuns 278 4=true := by decide +kernel

private theorem checked8 : checkRuns 278 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 278 4=1071783728 := by decide +kernel

private theorem valid8 : checkRuns 270 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 270 282,runSpatial i)=3184942596 :=
  @append_run_cost 270 278 4 2113158868 1071783728 (by decide) paid4 word8

theorem checked_run_part13 : checkRuns 270 12=true := valid8

theorem paid_run_part13 : (∑ i∈Ico 270 282,runSpatial i)=3184942596 := paid8

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H1131
