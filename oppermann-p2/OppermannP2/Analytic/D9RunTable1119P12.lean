import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 257 4=true := by decide +kernel

private theorem checked0 : checkRuns 257 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 257 4=890207277 := by decide +kernel

private theorem valid0 : checkRuns 257 4=true := checked0

private theorem paid0 : (∑ i∈Ico 257 261,runSpatial i)=890207277 :=
  @append_run_cost 257 257 4 0 890207277 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 261 4=true := by decide +kernel

private theorem checked4 : checkRuns 261 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 261 4=915220349 := by decide +kernel

private theorem valid4 : checkRuns 257 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 257 265,runSpatial i)=1805427626 :=
  @append_run_cost 257 261 4 890207277 915220349 (by decide) paid0 word4

private theorem fast8 : fastRuns 265 4=true := by decide +kernel

private theorem checked8 : checkRuns 265 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 265 4=1040834315 := by decide +kernel

private theorem valid8 : checkRuns 257 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 257 269,runSpatial i)=2846261941 :=
  @append_run_cost 257 265 4 1805427626 1040834315 (by decide) paid4 word8

theorem checked_run_part12 : checkRuns 257 12=true := valid8

theorem paid_run_part12 : (∑ i∈Ico 257 269,runSpatial i)=2846261941 := paid8

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H1119
