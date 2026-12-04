import OppermannP2.Analytic.D9RunTableFast1001Wide

namespace OppermannP2.D9Terminal.H1001Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 453 4=true := by decide +kernel

private theorem checked0 : checkRuns 453 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 453 4=5543929711 := by decide +kernel

private theorem valid0 : checkRuns 453 4=true := checked0

private theorem paid0 : (∑ i∈Ico 453 457,runSpatial i)=5543929711 :=
  @append_run_cost 453 453 4 0 5543929711 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 457 4=true := by decide +kernel

private theorem checked4 : checkRuns 457 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 457 4=5134252229 := by decide +kernel

private theorem valid4 : checkRuns 453 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 453 461,runSpatial i)=10678181940 :=
  @append_run_cost 453 457 4 5543929711 5134252229 (by decide) paid0 word4

private theorem fast8 : fastRuns 461 4=true := by decide +kernel

private theorem checked8 : checkRuns 461 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 461 4=5968243638 := by decide +kernel

private theorem valid8 : checkRuns 453 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 453 465,runSpatial i)=16646425578 :=
  @append_run_cost 453 461 4 10678181940 5968243638 (by decide) paid4 word8

private theorem fast12 : fastRuns 465 4=true := by decide +kernel

private theorem checked12 : checkRuns 465 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 465 4=8256555608 := by decide +kernel

private theorem valid12 : checkRuns 453 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 453 469,runSpatial i)=24902981186 :=
  @append_run_cost 453 465 4 16646425578 8256555608 (by decide) paid8 word12

private theorem fast16 : fastRuns 469 4=true := by decide +kernel

private theorem checked16 : checkRuns 469 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 469 4=8798460623 := by decide +kernel

private theorem valid16 : checkRuns 453 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 453 473,runSpatial i)=33701441809 :=
  @append_run_cost 453 469 4 24902981186 8798460623 (by decide) paid12 word16

theorem checked_run_part15 : checkRuns 453 20=true := valid16

theorem paid_run_part15 : (∑ i∈Ico 453 473,runSpatial i)=33701441809 := paid16

#print axioms checked_run_part15
#print axioms paid_run_part15

end OppermannP2.D9Terminal.H1001Wide
