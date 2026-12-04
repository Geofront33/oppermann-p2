import OppermannP2.Analytic.D9RunTableFast892

namespace OppermannP2.D9Terminal.H892

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 229 4=true := by decide +kernel

private theorem checked0 : checkRuns 229 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 229 4=3180829509 := by decide +kernel

private theorem valid0 : checkRuns 229 4=true := checked0

private theorem paid0 : (∑ i∈Ico 229 233,runSpatial i)=3180829509 :=
  @append_run_cost 229 229 4 0 3180829509 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 233 4=true := by decide +kernel

private theorem checked4 : checkRuns 233 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 233 4=3158618060 := by decide +kernel

private theorem valid4 : checkRuns 229 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 229 237,runSpatial i)=6339447569 :=
  @append_run_cost 229 233 4 3180829509 3158618060 (by decide) paid0 word4

private theorem fast8 : fastRuns 237 4=true := by decide +kernel

private theorem checked8 : checkRuns 237 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 237 4=3003595761 := by decide +kernel

private theorem valid8 : checkRuns 229 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 229 241,runSpatial i)=9343043330 :=
  @append_run_cost 229 237 4 6339447569 3003595761 (by decide) paid4 word8

private theorem fast12 : fastRuns 241 4=true := by decide +kernel

private theorem checked12 : checkRuns 241 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 241 4=2614338237 := by decide +kernel

private theorem valid12 : checkRuns 229 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 229 245,runSpatial i)=11957381567 :=
  @append_run_cost 229 241 4 9343043330 2614338237 (by decide) paid8 word12

private theorem fast16 : fastRuns 245 4=true := by decide +kernel

private theorem checked16 : checkRuns 245 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 245 4=1556602681 := by decide +kernel

private theorem valid16 : checkRuns 229 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 229 249,runSpatial i)=13513984248 :=
  @append_run_cost 229 245 4 11957381567 1556602681 (by decide) paid12 word16

private theorem fast20 : fastRuns 249 4=true := by decide +kernel

private theorem checked20 : checkRuns 249 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 249 4=2108521044 := by decide +kernel

private theorem valid20 : checkRuns 229 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 229 253,runSpatial i)=15622505292 :=
  @append_run_cost 229 249 4 13513984248 2108521044 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 229 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 229 253,runSpatial i)=15622505292 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H892
