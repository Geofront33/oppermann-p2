import OppermannP2.Analytic.D9RunTableFast799

namespace OppermannP2.D9Terminal.H799

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 179 4=true := by decide +kernel

private theorem checked0 : checkRuns 179 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 179 4=2780772330 := by decide +kernel

private theorem valid0 : checkRuns 179 4=true := checked0

private theorem paid0 : (∑ i∈Ico 179 183,runSpatial i)=2780772330 :=
  @append_run_cost 179 179 4 0 2780772330 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 183 4=true := by decide +kernel

private theorem checked4 : checkRuns 183 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 183 4=3201872093 := by decide +kernel

private theorem valid4 : checkRuns 179 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 179 187,runSpatial i)=5982644423 :=
  @append_run_cost 179 183 4 2780772330 3201872093 (by decide) paid0 word4

private theorem fast8 : fastRuns 187 4=true := by decide +kernel

private theorem checked8 : checkRuns 187 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 187 4=3227772377 := by decide +kernel

private theorem valid8 : checkRuns 179 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 179 191,runSpatial i)=9210416800 :=
  @append_run_cost 179 187 4 5982644423 3227772377 (by decide) paid4 word8

private theorem fast12 : fastRuns 191 4=true := by decide +kernel

private theorem checked12 : checkRuns 191 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 191 4=3216155019 := by decide +kernel

private theorem valid12 : checkRuns 179 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 179 195,runSpatial i)=12426571819 :=
  @append_run_cost 179 191 4 9210416800 3216155019 (by decide) paid8 word12

private theorem fast16 : fastRuns 195 4=true := by decide +kernel

private theorem checked16 : checkRuns 195 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 195 4=3200678220 := by decide +kernel

private theorem valid16 : checkRuns 179 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 179 199,runSpatial i)=15627250039 :=
  @append_run_cost 179 195 4 12426571819 3200678220 (by decide) paid12 word16

private theorem fast20 : fastRuns 199 4=true := by decide +kernel

private theorem checked20 : checkRuns 199 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 199 4=3180330056 := by decide +kernel

private theorem valid20 : checkRuns 179 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 179 203,runSpatial i)=18807580095 :=
  @append_run_cost 179 199 4 15627250039 3180330056 (by decide) paid16 word20

theorem checked_run_part4 : checkRuns 179 24=true := valid20

theorem paid_run_part4 : (∑ i∈Ico 179 203,runSpatial i)=18807580095 := paid20

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H799
