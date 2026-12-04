import OppermannP2.Analytic.D9RunTableFast892

namespace OppermannP2.D9Terminal.H892

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 325 4=true := by decide +kernel

private theorem checked0 : checkRuns 325 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 325 4=1604187556 := by decide +kernel

private theorem valid0 : checkRuns 325 4=true := checked0

private theorem paid0 : (∑ i∈Ico 325 329,runSpatial i)=1604187556 :=
  @append_run_cost 325 325 4 0 1604187556 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 329 4=true := by decide +kernel

private theorem checked4 : checkRuns 329 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 329 4=2062618182 := by decide +kernel

private theorem valid4 : checkRuns 325 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 325 333,runSpatial i)=3666805738 :=
  @append_run_cost 325 329 4 1604187556 2062618182 (by decide) paid0 word4

private theorem fast8 : fastRuns 333 4=true := by decide +kernel

private theorem checked8 : checkRuns 333 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 333 4=1911383912 := by decide +kernel

private theorem valid8 : checkRuns 325 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 325 337,runSpatial i)=5578189650 :=
  @append_run_cost 325 333 4 3666805738 1911383912 (by decide) paid4 word8

private theorem fast12 : fastRuns 337 4=true := by decide +kernel

private theorem checked12 : checkRuns 337 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 337 4=1779614183 := by decide +kernel

private theorem valid12 : checkRuns 325 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 325 341,runSpatial i)=7357803833 :=
  @append_run_cost 325 337 4 5578189650 1779614183 (by decide) paid8 word12

private theorem fast16 : fastRuns 341 4=true := by decide +kernel

private theorem checked16 : checkRuns 341 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 341 4=1740336753 := by decide +kernel

private theorem valid16 : checkRuns 325 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 325 345,runSpatial i)=9098140586 :=
  @append_run_cost 325 341 4 7357803833 1740336753 (by decide) paid12 word16

private theorem fast20 : fastRuns 345 4=true := by decide +kernel

private theorem checked20 : checkRuns 345 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 345 4=1778062247 := by decide +kernel

private theorem valid20 : checkRuns 325 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 325 349,runSpatial i)=10876202833 :=
  @append_run_cost 325 345 4 9098140586 1778062247 (by decide) paid16 word20

theorem checked_run_part10 : checkRuns 325 24=true := valid20

theorem paid_run_part10 : (∑ i∈Ico 325 349,runSpatial i)=10876202833 := paid20

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H892
