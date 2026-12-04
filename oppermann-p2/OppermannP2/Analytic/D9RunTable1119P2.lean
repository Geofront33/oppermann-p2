import OppermannP2.Analytic.D9RunTableBase1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checked0 : checkRuns 137 4=true := by decide +kernel

private theorem word0 : runSpatialGroup 137 4=131799689 := by decide +kernel

private theorem valid0 : checkRuns 137 4=true := checked0

private theorem paid0 : (∑ i∈Ico 137 141,runSpatial i)=131799689 :=
  @append_run_cost 137 137 4 0 131799689 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem checked4 : checkRuns 141 4=true := by decide +kernel

private theorem word4 : runSpatialGroup 141 4=130948839 := by decide +kernel

private theorem valid4 : checkRuns 137 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 137 145,runSpatial i)=262748528 :=
  @append_run_cost 137 141 4 131799689 130948839 (by decide) paid0 word4

private theorem checked8 : checkRuns 145 4=true := by decide +kernel

private theorem word8 : runSpatialGroup 145 4=130138625 := by decide +kernel

private theorem valid8 : checkRuns 137 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 137 149,runSpatial i)=392887153 :=
  @append_run_cost 137 145 4 262748528 130138625 (by decide) paid4 word8

theorem checked_run_part2 : checkRuns 137 12=true := valid8

theorem paid_run_part2 : (∑ i∈Ico 137 149,runSpatial i)=392887153 := paid8

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H1119
