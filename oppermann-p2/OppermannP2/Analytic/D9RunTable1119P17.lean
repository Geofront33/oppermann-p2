import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 317 4=true := by decide +kernel

private theorem checked0 : checkRuns 317 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 317 4=966030295 := by decide +kernel

private theorem valid0 : checkRuns 317 4=true := checked0

private theorem paid0 : (∑ i∈Ico 317 321,runSpatial i)=966030295 :=
  @append_run_cost 317 317 4 0 966030295 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 321 4=true := by decide +kernel

private theorem checked4 : checkRuns 321 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 321 4=920156464 := by decide +kernel

private theorem valid4 : checkRuns 317 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 317 325,runSpatial i)=1886186759 :=
  @append_run_cost 317 321 4 966030295 920156464 (by decide) paid0 word4

private theorem fast8 : fastRuns 325 4=true := by decide +kernel

private theorem checked8 : checkRuns 325 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 325 4=887839586 := by decide +kernel

private theorem valid8 : checkRuns 317 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 317 329,runSpatial i)=2774026345 :=
  @append_run_cost 317 325 4 1886186759 887839586 (by decide) paid4 word8

theorem checked_run_part17 : checkRuns 317 12=true := valid8

theorem paid_run_part17 : (∑ i∈Ico 317 329,runSpatial i)=2774026345 := paid8

#print axioms checked_run_part17
#print axioms paid_run_part17

end OppermannP2.D9Terminal.H1119
