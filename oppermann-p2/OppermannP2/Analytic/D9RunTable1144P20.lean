import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 355 4=true := by decide +kernel

private theorem checked0 : checkRuns 355 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 355 4=814519499 := by decide +kernel

private theorem valid0 : checkRuns 355 4=true := checked0

private theorem paid0 : (∑ i∈Ico 355 359,runSpatial i)=814519499 :=
  @append_run_cost 355 355 4 0 814519499 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 359 4=true := by decide +kernel

private theorem checked4 : checkRuns 359 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 359 4=777487251 := by decide +kernel

private theorem valid4 : checkRuns 355 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 355 363,runSpatial i)=1592006750 :=
  @append_run_cost 355 359 4 814519499 777487251 (by decide) paid0 word4

private theorem fast8 : fastRuns 363 4=true := by decide +kernel

private theorem checked8 : checkRuns 363 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 363 4=742515602 := by decide +kernel

private theorem valid8 : checkRuns 355 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 355 367,runSpatial i)=2334522352 :=
  @append_run_cost 355 363 4 1592006750 742515602 (by decide) paid4 word8

theorem checked_run_part20 : checkRuns 355 12=true := valid8

theorem paid_run_part20 : (∑ i∈Ico 355 367,runSpatial i)=2334522352 := paid8

#print axioms checked_run_part20
#print axioms paid_run_part20

end OppermannP2.D9Terminal.H1144
