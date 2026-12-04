import OppermannP2.Analytic.D9RunTableFast779

namespace OppermannP2.D9Terminal.H779

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 275 4=true := by decide +kernel

private theorem checked0 : checkRuns 275 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 275 4=2013323996 := by decide +kernel

private theorem valid0 : checkRuns 275 4=true := checked0

private theorem paid0 : (∑ i∈Ico 275 279,runSpatial i)=2013323996 :=
  @append_run_cost 275 275 4 0 2013323996 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 279 4=true := by decide +kernel

private theorem checked4 : checkRuns 279 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 279 4=2212098962 := by decide +kernel

private theorem valid4 : checkRuns 275 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 275 283,runSpatial i)=4225422958 :=
  @append_run_cost 275 279 4 2013323996 2212098962 (by decide) paid0 word4

private theorem fast8 : fastRuns 283 4=true := by decide +kernel

private theorem checked8 : checkRuns 283 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 283 4=2113406951 := by decide +kernel

private theorem valid8 : checkRuns 275 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 275 287,runSpatial i)=6338829909 :=
  @append_run_cost 275 283 4 4225422958 2113406951 (by decide) paid4 word8

private theorem fast12 : fastRuns 287 4=true := by decide +kernel

private theorem checked12 : checkRuns 287 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 287 4=1977475705 := by decide +kernel

private theorem valid12 : checkRuns 275 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 275 291,runSpatial i)=8316305614 :=
  @append_run_cost 275 287 4 6338829909 1977475705 (by decide) paid8 word12

private theorem fast16 : fastRuns 291 4=true := by decide +kernel

private theorem checked16 : checkRuns 291 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 291 4=2091124394 := by decide +kernel

private theorem valid16 : checkRuns 275 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 275 295,runSpatial i)=10407430008 :=
  @append_run_cost 275 291 4 8316305614 2091124394 (by decide) paid12 word16

private theorem fast20 : fastRuns 295 4=true := by decide +kernel

private theorem checked20 : checkRuns 295 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 295 4=2029736924 := by decide +kernel

private theorem valid20 : checkRuns 275 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 275 299,runSpatial i)=12437166932 :=
  @append_run_cost 275 295 4 10407430008 2029736924 (by decide) paid16 word20

theorem checked_run_part8 : checkRuns 275 24=true := valid20

theorem paid_run_part8 : (∑ i∈Ico 275 299,runSpatial i)=12437166932 := paid20

#print axioms checked_run_part8
#print axioms paid_run_part8

end OppermannP2.D9Terminal.H779
