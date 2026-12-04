import OppermannP2.Analytic.D9RunTableFast987Wide

namespace OppermannP2.D9Terminal.H987Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 429 4=true := by decide +kernel

private theorem checked0 : checkRuns 429 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 429 4=3992952249 := by decide +kernel

private theorem valid0 : checkRuns 429 4=true := checked0

private theorem paid0 : (∑ i∈Ico 429 433,runSpatial i)=3992952249 :=
  @append_run_cost 429 429 4 0 3992952249 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 433 4=true := by decide +kernel

private theorem checked4 : checkRuns 433 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 433 4=4168639153 := by decide +kernel

private theorem valid4 : checkRuns 429 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 429 437,runSpatial i)=8161591402 :=
  @append_run_cost 429 433 4 3992952249 4168639153 (by decide) paid0 word4

private theorem fast8 : fastRuns 437 4=true := by decide +kernel

private theorem checked8 : checkRuns 437 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 437 4=3952329684 := by decide +kernel

private theorem valid8 : checkRuns 429 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 429 441,runSpatial i)=12113921086 :=
  @append_run_cost 429 437 4 8161591402 3952329684 (by decide) paid4 word8

private theorem fast12 : fastRuns 441 4=true := by decide +kernel

private theorem checked12 : checkRuns 441 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 441 4=4542772119 := by decide +kernel

private theorem valid12 : checkRuns 429 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 429 445,runSpatial i)=16656693205 :=
  @append_run_cost 429 441 4 12113921086 4542772119 (by decide) paid8 word12

private theorem fast16 : fastRuns 445 4=true := by decide +kernel

private theorem checked16 : checkRuns 445 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 445 4=6099043334 := by decide +kernel

private theorem valid16 : checkRuns 429 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 429 449,runSpatial i)=22755736539 :=
  @append_run_cost 429 445 4 16656693205 6099043334 (by decide) paid12 word16

private theorem fast20 : fastRuns 449 4=true := by decide +kernel

private theorem checked20 : checkRuns 449 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 449 4=6694044295 := by decide +kernel

private theorem valid20 : checkRuns 429 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 429 453,runSpatial i)=29449780834 :=
  @append_run_cost 429 449 4 22755736539 6694044295 (by decide) paid16 word20

theorem checked_run_part14 : checkRuns 429 24=true := valid20

theorem paid_run_part14 : (∑ i∈Ico 429 453,runSpatial i)=29449780834 := paid20

#print axioms checked_run_part14
#print axioms paid_run_part14

end OppermannP2.D9Terminal.H987Wide
