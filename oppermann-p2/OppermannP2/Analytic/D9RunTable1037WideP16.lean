import OppermannP2.Analytic.D9RunTableFast1037Wide

namespace OppermannP2.D9Terminal.H1037Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 477 4=true := by decide +kernel

private theorem checked0 : checkRuns 477 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 477 4=5021090603 := by decide +kernel

private theorem valid0 : checkRuns 477 4=true := checked0

private theorem paid0 : (∑ i∈Ico 477 481,runSpatial i)=5021090603 :=
  @append_run_cost 477 477 4 0 5021090603 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 481 4=true := by decide +kernel

private theorem checked4 : checkRuns 481 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 481 4=5354910199 := by decide +kernel

private theorem valid4 : checkRuns 477 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 477 485,runSpatial i)=10376000802 :=
  @append_run_cost 477 481 4 5021090603 5354910199 (by decide) paid0 word4

private theorem fast8 : fastRuns 485 4=true := by decide +kernel

private theorem checked8 : checkRuns 485 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 485 4=5813109206 := by decide +kernel

private theorem valid8 : checkRuns 477 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 477 489,runSpatial i)=16189110008 :=
  @append_run_cost 477 485 4 10376000802 5813109206 (by decide) paid4 word8

private theorem fast12 : fastRuns 489 1=true := by decide +kernel

private theorem checked12 : checkRuns 489 1=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 489 1=1266088543 := by decide +kernel

private theorem valid12 : checkRuns 477 13=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 477 490,runSpatial i)=17455198551 :=
  @append_run_cost 477 489 1 16189110008 1266088543 (by decide) paid8 word12

theorem checked_run_part16 : checkRuns 477 13=true := valid12

theorem paid_run_part16 : (∑ i∈Ico 477 490,runSpatial i)=17455198551 := paid12

#print axioms checked_run_part16
#print axioms paid_run_part16

end OppermannP2.D9Terminal.H1037Wide
