import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 281 4=true := by decide +kernel

private theorem checked0 : checkRuns 281 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 281 4=1071319888 := by decide +kernel

private theorem valid0 : checkRuns 281 4=true := checked0

private theorem paid0 : (∑ i∈Ico 281 285,runSpatial i)=1071319888 :=
  @append_run_cost 281 281 4 0 1071319888 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 285 4=true := by decide +kernel

private theorem checked4 : checkRuns 285 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 285 4=1068059454 := by decide +kernel

private theorem valid4 : checkRuns 281 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 281 289,runSpatial i)=2139379342 :=
  @append_run_cost 281 285 4 1071319888 1068059454 (by decide) paid0 word4

private theorem fast8 : fastRuns 289 4=true := by decide +kernel

private theorem checked8 : checkRuns 289 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 289 4=1190061187 := by decide +kernel

private theorem valid8 : checkRuns 281 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 281 293,runSpatial i)=3329440529 :=
  @append_run_cost 281 289 4 2139379342 1190061187 (by decide) paid4 word8

theorem checked_run_part14 : checkRuns 281 12=true := valid8

theorem paid_run_part14 : (∑ i∈Ico 281 293,runSpatial i)=3329440529 := paid8

#print axioms checked_run_part14
#print axioms paid_run_part14

end OppermannP2.D9Terminal.H1119
