import OppermannP2.Analytic.D9RunTableBase1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checked0 : checkRuns 125 4=true := by decide +kernel

private theorem word0 : runSpatialGroup 125 4=134635415 := by decide +kernel

private theorem valid0 : checkRuns 125 4=true := checked0

private theorem paid0 : (∑ i∈Ico 125 129,runSpatial i)=134635415 :=
  @append_run_cost 125 125 4 0 134635415 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem checked4 : checkRuns 129 4=true := by decide +kernel

private theorem word4 : runSpatialGroup 129 4=133638520 := by decide +kernel

private theorem valid4 : checkRuns 125 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 125 133,runSpatial i)=268273935 :=
  @append_run_cost 125 129 4 134635415 133638520 (by decide) paid0 word4

private theorem checked8 : checkRuns 133 4=true := by decide +kernel

private theorem word8 : runSpatialGroup 133 4=132694326 := by decide +kernel

private theorem valid8 : checkRuns 125 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 125 137,runSpatial i)=400968261 :=
  @append_run_cost 125 133 4 268273935 132694326 (by decide) paid4 word8

theorem checked_run_part1 : checkRuns 125 12=true := valid8

theorem paid_run_part1 : (∑ i∈Ico 125 137,runSpatial i)=400968261 := paid8

#print axioms checked_run_part1
#print axioms paid_run_part1

end OppermannP2.D9Terminal.H1119
