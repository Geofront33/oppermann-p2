import OppermannP2.Analytic.D9RunTableFast1026Wide

namespace OppermannP2.D9Terminal.H1026Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 453 4=true := by decide +kernel

private theorem checked0 : checkRuns 453 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 453 4=2805535983 := by decide +kernel

private theorem valid0 : checkRuns 453 4=true := checked0

private theorem paid0 : (∑ i∈Ico 453 457,runSpatial i)=2805535983 :=
  @append_run_cost 453 453 4 0 2805535983 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 457 4=true := by decide +kernel

private theorem checked4 : checkRuns 457 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 457 4=3909032212 := by decide +kernel

private theorem valid4 : checkRuns 453 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 453 461,runSpatial i)=6714568195 :=
  @append_run_cost 453 457 4 2805535983 3909032212 (by decide) paid0 word4

private theorem fast8 : fastRuns 461 4=true := by decide +kernel

private theorem checked8 : checkRuns 461 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 461 4=3539891992 := by decide +kernel

private theorem valid8 : checkRuns 453 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 453 465,runSpatial i)=10254460187 :=
  @append_run_cost 453 461 4 6714568195 3539891992 (by decide) paid4 word8

private theorem fast12 : fastRuns 465 4=true := by decide +kernel

private theorem checked12 : checkRuns 465 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 465 4=4105064048 := by decide +kernel

private theorem valid12 : checkRuns 453 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 453 469,runSpatial i)=14359524235 :=
  @append_run_cost 453 465 4 10254460187 4105064048 (by decide) paid8 word12

private theorem fast16 : fastRuns 469 4=true := by decide +kernel

private theorem checked16 : checkRuns 469 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 469 4=4899806804 := by decide +kernel

private theorem valid16 : checkRuns 453 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 453 473,runSpatial i)=19259331039 :=
  @append_run_cost 453 469 4 14359524235 4899806804 (by decide) paid12 word16

private theorem fast20 : fastRuns 473 4=true := by decide +kernel

private theorem checked20 : checkRuns 473 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 473 4=5700872819 := by decide +kernel

private theorem valid20 : checkRuns 453 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 453 477,runSpatial i)=24960203858 :=
  @append_run_cost 453 473 4 19259331039 5700872819 (by decide) paid16 word20

theorem checked_run_part15 : checkRuns 453 24=true := valid20

theorem paid_run_part15 : (∑ i∈Ico 453 477,runSpatial i)=24960203858 := paid20

#print axioms checked_run_part15
#print axioms paid_run_part15

end OppermannP2.D9Terminal.H1026Wide
