import OppermannP2.Analytic.D9RunTableFast941Wide

namespace OppermannP2.D9Terminal.H941Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 429 4=true := by decide +kernel

private theorem checked0 : checkRuns 429 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 429 4=7122357319 := by decide +kernel

private theorem valid0 : checkRuns 429 4=true := checked0

private theorem paid0 : (∑ i∈Ico 429 433,runSpatial i)=7122357319 :=
  @append_run_cost 429 429 4 0 7122357319 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 433 4=true := by decide +kernel

private theorem checked4 : checkRuns 433 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 433 4=8319751899 := by decide +kernel

private theorem valid4 : checkRuns 429 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 429 437,runSpatial i)=15442109218 :=
  @append_run_cost 429 433 4 7122357319 8319751899 (by decide) paid0 word4

private theorem fast8 : fastRuns 437 4=true := by decide +kernel

private theorem checked8 : checkRuns 437 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 437 4=8839647318 := by decide +kernel

private theorem valid8 : checkRuns 429 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 429 441,runSpatial i)=24281756536 :=
  @append_run_cost 429 437 4 15442109218 8839647318 (by decide) paid4 word8

private theorem fast12 : fastRuns 441 2=true := by decide +kernel

private theorem checked12 : checkRuns 441 2=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 441 2=6124318729 := by decide +kernel

private theorem valid12 : checkRuns 429 14=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 429 443,runSpatial i)=30406075265 :=
  @append_run_cost 429 441 2 24281756536 6124318729 (by decide) paid8 word12

theorem checked_run_part14 : checkRuns 429 14=true := valid12

theorem paid_run_part14 : (∑ i∈Ico 429 443,runSpatial i)=30406075265 := paid12

#print axioms checked_run_part14
#print axioms paid_run_part14

end OppermannP2.D9Terminal.H941Wide
