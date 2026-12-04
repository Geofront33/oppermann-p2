import OppermannP2.Analytic.D9RunTableFast779

namespace OppermannP2.D9Terminal.H779

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 347 4=true := by decide +kernel

private theorem checked0 : checkRuns 347 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 347 4=5546390235 := by decide +kernel

private theorem valid0 : checkRuns 347 4=true := checked0

private theorem paid0 : (∑ i∈Ico 347 351,runSpatial i)=5546390235 :=
  @append_run_cost 347 347 4 0 5546390235 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 351 4=true := by decide +kernel

private theorem checked4 : checkRuns 351 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 351 4=6675700470 := by decide +kernel

private theorem valid4 : checkRuns 347 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 347 355,runSpatial i)=12222090705 :=
  @append_run_cost 347 351 4 5546390235 6675700470 (by decide) paid0 word4

private theorem fast8 : fastRuns 355 4=true := by decide +kernel

private theorem checked8 : checkRuns 355 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 355 4=7693744776 := by decide +kernel

private theorem valid8 : checkRuns 347 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 347 359,runSpatial i)=19915835481 :=
  @append_run_cost 347 355 4 12222090705 7693744776 (by decide) paid4 word8

private theorem fast12 : fastRuns 359 3=true := by decide +kernel

private theorem checked12 : checkRuns 359 3=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 359 3=6369785123 := by decide +kernel

private theorem valid12 : checkRuns 347 15=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 347 362,runSpatial i)=26285620604 :=
  @append_run_cost 347 359 3 19915835481 6369785123 (by decide) paid8 word12

theorem checked_run_part11 : checkRuns 347 15=true := valid12

theorem paid_run_part11 : (∑ i∈Ico 347 362,runSpatial i)=26285620604 := paid12

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H779
