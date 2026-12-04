import OppermannP2.Analytic.D9RunTableFast809

namespace OppermannP2.D9Terminal.H809

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 179 4=true := by decide +kernel

private theorem checked0 : checkRuns 179 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 179 4=2307309688 := by decide +kernel

private theorem valid0 : checkRuns 179 4=true := checked0

private theorem paid0 : (∑ i∈Ico 179 183,runSpatial i)=2307309688 :=
  @append_run_cost 179 179 4 0 2307309688 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 183 4=true := by decide +kernel

private theorem checked4 : checkRuns 183 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 183 4=2382992661 := by decide +kernel

private theorem valid4 : checkRuns 179 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 179 187,runSpatial i)=4690302349 :=
  @append_run_cost 179 183 4 2307309688 2382992661 (by decide) paid0 word4

private theorem fast8 : fastRuns 187 4=true := by decide +kernel

private theorem checked8 : checkRuns 187 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 187 4=2753409578 := by decide +kernel

private theorem valid8 : checkRuns 179 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 179 191,runSpatial i)=7443711927 :=
  @append_run_cost 179 187 4 4690302349 2753409578 (by decide) paid4 word8

private theorem fast12 : fastRuns 191 4=true := by decide +kernel

private theorem checked12 : checkRuns 191 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 191 4=2801802172 := by decide +kernel

private theorem valid12 : checkRuns 179 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 179 195,runSpatial i)=10245514099 :=
  @append_run_cost 179 191 4 7443711927 2801802172 (by decide) paid8 word12

private theorem fast16 : fastRuns 195 4=true := by decide +kernel

private theorem checked16 : checkRuns 195 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 195 4=2791299868 := by decide +kernel

private theorem valid16 : checkRuns 179 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 179 199,runSpatial i)=13036813967 :=
  @append_run_cost 179 195 4 10245514099 2791299868 (by decide) paid12 word16

private theorem fast20 : fastRuns 199 4=true := by decide +kernel

private theorem checked20 : checkRuns 199 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 199 4=3110062277 := by decide +kernel

private theorem valid20 : checkRuns 179 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 179 203,runSpatial i)=16146876244 :=
  @append_run_cost 179 199 4 13036813967 3110062277 (by decide) paid16 word20

theorem checked_run_part4 : checkRuns 179 24=true := valid20

theorem paid_run_part4 : (∑ i∈Ico 179 203,runSpatial i)=16146876244 := paid20

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H809
