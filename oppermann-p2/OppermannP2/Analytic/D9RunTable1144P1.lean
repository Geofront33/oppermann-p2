import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 127 4=true := by decide +kernel

private theorem checked0 : checkRuns 127 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 127 4=133777188 := by decide +kernel

private theorem valid0 : checkRuns 127 4=true := checked0

private theorem paid0 : (∑ i∈Ico 127 131,runSpatial i)=133777188 :=
  @append_run_cost 127 127 4 0 133777188 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 131 4=true := by decide +kernel

private theorem checked4 : checkRuns 131 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 131 4=132791658 := by decide +kernel

private theorem valid4 : checkRuns 127 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 127 135,runSpatial i)=266568846 :=
  @append_run_cost 127 131 4 133777188 132791658 (by decide) paid0 word4

private theorem fast8 : fastRuns 135 4=true := by decide +kernel

private theorem checked8 : checkRuns 135 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 135 4=131856926 := by decide +kernel

private theorem valid8 : checkRuns 127 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 127 139,runSpatial i)=398425772 :=
  @append_run_cost 127 135 4 266568846 131856926 (by decide) paid4 word8

theorem checked_run_part1 : checkRuns 127 12=true := valid8

theorem paid_run_part1 : (∑ i∈Ico 127 139,runSpatial i)=398425772 := paid8

#print axioms checked_run_part1
#print axioms paid_run_part1

end OppermannP2.D9Terminal.H1144
