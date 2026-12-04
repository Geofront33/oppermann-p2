import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 245 4=true := by decide +kernel

private theorem checked0 : checkRuns 245 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 245 4=750048211 := by decide +kernel

private theorem valid0 : checkRuns 245 4=true := checked0

private theorem paid0 : (∑ i∈Ico 245 249,runSpatial i)=750048211 :=
  @append_run_cost 245 245 4 0 750048211 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 249 4=true := by decide +kernel

private theorem checked4 : checkRuns 249 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 249 4=769524651 := by decide +kernel

private theorem valid4 : checkRuns 245 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 245 253,runSpatial i)=1519572862 :=
  @append_run_cost 245 249 4 750048211 769524651 (by decide) paid0 word4

private theorem fast8 : fastRuns 253 4=true := by decide +kernel

private theorem checked8 : checkRuns 253 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 253 4=874977559 := by decide +kernel

private theorem valid8 : checkRuns 245 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 245 257,runSpatial i)=2394550421 :=
  @append_run_cost 245 253 4 1519572862 874977559 (by decide) paid4 word8

theorem checked_run_part11 : checkRuns 245 12=true := valid8

theorem paid_run_part11 : (∑ i∈Ico 245 257,runSpatial i)=2394550421 := paid8

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H1119
