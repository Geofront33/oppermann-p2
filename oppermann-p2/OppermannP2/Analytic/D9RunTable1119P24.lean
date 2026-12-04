import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 401 4=true := by decide +kernel

private theorem checked0 : checkRuns 401 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 401 4=778052513 := by decide +kernel

private theorem valid0 : checkRuns 401 4=true := checked0

private theorem paid0 : (∑ i∈Ico 401 405,runSpatial i)=778052513 :=
  @append_run_cost 401 401 4 0 778052513 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 405 4=true := by decide +kernel

private theorem checked4 : checkRuns 405 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 405 4=760696512 := by decide +kernel

private theorem valid4 : checkRuns 401 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 401 409,runSpatial i)=1538749025 :=
  @append_run_cost 401 405 4 778052513 760696512 (by decide) paid0 word4

private theorem fast8 : fastRuns 409 4=true := by decide +kernel

private theorem checked8 : checkRuns 409 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 409 4=819083974 := by decide +kernel

private theorem valid8 : checkRuns 401 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 401 413,runSpatial i)=2357832999 :=
  @append_run_cost 401 409 4 1538749025 819083974 (by decide) paid4 word8

theorem checked_run_part24 : checkRuns 401 12=true := valid8

theorem paid_run_part24 : (∑ i∈Ico 401 413,runSpatial i)=2357832999 := paid8

#print axioms checked_run_part24
#print axioms paid_run_part24

end OppermannP2.D9Terminal.H1119
