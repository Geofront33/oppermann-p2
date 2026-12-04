import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 499 4=true := by decide +kernel

private theorem checked0 : checkRuns 499 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 499 4=1374804711 := by decide +kernel

private theorem valid0 : checkRuns 499 4=true := checked0

private theorem paid0 : (∑ i∈Ico 499 503,runSpatial i)=1374804711 :=
  @append_run_cost 499 499 4 0 1374804711 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 503 4=true := by decide +kernel

private theorem checked4 : checkRuns 503 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 503 4=1590089128 := by decide +kernel

private theorem valid4 : checkRuns 499 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 499 507,runSpatial i)=2964893839 :=
  @append_run_cost 499 503 4 1374804711 1590089128 (by decide) paid0 word4

private theorem fast8 : fastRuns 507 4=true := by decide +kernel

private theorem checked8 : checkRuns 507 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 507 4=1572671884 := by decide +kernel

private theorem valid8 : checkRuns 499 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 499 511,runSpatial i)=4537565723 :=
  @append_run_cost 499 507 4 2964893839 1572671884 (by decide) paid4 word8

theorem checked_run_part32 : checkRuns 499 12=true := valid8

theorem paid_run_part32 : (∑ i∈Ico 499 511,runSpatial i)=4537565723 := paid8

#print axioms checked_run_part32
#print axioms paid_run_part32

end OppermannP2.D9Terminal.H1144
