import OppermannP2.Analytic.D9RunTableFast1058Wide

namespace OppermannP2.D9Terminal.H1058Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 477 4=true := by decide +kernel

private theorem checked0 : checkRuns 477 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 477 4=2727577958 := by decide +kernel

private theorem valid0 : checkRuns 477 4=true := checked0

private theorem paid0 : (∑ i∈Ico 477 481,runSpatial i)=2727577958 :=
  @append_run_cost 477 477 4 0 2727577958 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 481 4=true := by decide +kernel

private theorem checked4 : checkRuns 481 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 481 4=2701647224 := by decide +kernel

private theorem valid4 : checkRuns 477 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 477 485,runSpatial i)=5429225182 :=
  @append_run_cost 477 481 4 2727577958 2701647224 (by decide) paid0 word4

private theorem fast8 : fastRuns 485 4=true := by decide +kernel

private theorem checked8 : checkRuns 485 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 485 4=3241822513 := by decide +kernel

private theorem valid8 : checkRuns 477 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 477 489,runSpatial i)=8671047695 :=
  @append_run_cost 477 485 4 5429225182 3241822513 (by decide) paid4 word8

private theorem fast12 : fastRuns 489 4=true := by decide +kernel

private theorem checked12 : checkRuns 489 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 489 4=3744933217 := by decide +kernel

private theorem valid12 : checkRuns 477 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 477 493,runSpatial i)=12415980912 :=
  @append_run_cost 477 489 4 8671047695 3744933217 (by decide) paid8 word12

private theorem fast16 : fastRuns 493 4=true := by decide +kernel

private theorem checked16 : checkRuns 493 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 493 4=3736054270 := by decide +kernel

private theorem valid16 : checkRuns 477 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 477 497,runSpatial i)=16152035182 :=
  @append_run_cost 477 493 4 12415980912 3736054270 (by decide) paid12 word16

private theorem fast20 : fastRuns 497 3=true := by decide +kernel

private theorem checked20 : checkRuns 497 3=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 497 3=3839835482 := by decide +kernel

private theorem valid20 : checkRuns 477 23=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 477 500,runSpatial i)=19991870664 :=
  @append_run_cost 477 497 3 16152035182 3839835482 (by decide) paid16 word20

theorem checked_run_part16 : checkRuns 477 23=true := valid20

theorem paid_run_part16 : (∑ i∈Ico 477 500,runSpatial i)=19991870664 := paid20

#print axioms checked_run_part16
#print axioms paid_run_part16

end OppermannP2.D9Terminal.H1058Wide
