import OppermannP2.Analytic.D9RunTableFast1001Wide

namespace OppermannP2.D9Terminal.H1001Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 381 4=true := by decide +kernel

private theorem checked0 : checkRuns 381 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 381 4=1178356317 := by decide +kernel

private theorem valid0 : checkRuns 381 4=true := checked0

private theorem paid0 : (∑ i∈Ico 381 385,runSpatial i)=1178356317 :=
  @append_run_cost 381 381 4 0 1178356317 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 385 4=true := by decide +kernel

private theorem checked4 : checkRuns 385 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 385 4=1220210398 := by decide +kernel

private theorem valid4 : checkRuns 381 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 381 389,runSpatial i)=2398566715 :=
  @append_run_cost 381 385 4 1178356317 1220210398 (by decide) paid0 word4

private theorem fast8 : fastRuns 389 4=true := by decide +kernel

private theorem checked8 : checkRuns 389 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 389 4=1450205013 := by decide +kernel

private theorem valid8 : checkRuns 381 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 381 393,runSpatial i)=3848771728 :=
  @append_run_cost 381 389 4 2398566715 1450205013 (by decide) paid4 word8

private theorem fast12 : fastRuns 393 4=true := by decide +kernel

private theorem checked12 : checkRuns 393 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 393 4=1017205563 := by decide +kernel

private theorem valid12 : checkRuns 381 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 381 397,runSpatial i)=4865977291 :=
  @append_run_cost 381 393 4 3848771728 1017205563 (by decide) paid8 word12

private theorem fast16 : fastRuns 397 4=true := by decide +kernel

private theorem checked16 : checkRuns 397 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 397 4=1164818388 := by decide +kernel

private theorem valid16 : checkRuns 381 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 381 401,runSpatial i)=6030795679 :=
  @append_run_cost 381 397 4 4865977291 1164818388 (by decide) paid12 word16

private theorem fast20 : fastRuns 401 4=true := by decide +kernel

private theorem checked20 : checkRuns 401 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 401 4=1604684945 := by decide +kernel

private theorem valid20 : checkRuns 381 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 381 405,runSpatial i)=7635480624 :=
  @append_run_cost 381 401 4 6030795679 1604684945 (by decide) paid16 word20

theorem checked_run_part12 : checkRuns 381 24=true := valid20

theorem paid_run_part12 : (∑ i∈Ico 381 405,runSpatial i)=7635480624 := paid20

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H1001Wide
