import OppermannP2.Analytic.D9RunTableFast704

namespace OppermannP2.D9Terminal.H704

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 238 4=true := by decide +kernel

private theorem checked0 : checkRuns 238 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 238 4=2042271336 := by decide +kernel

private theorem valid0 : checkRuns 238 4=true := checked0

private theorem paid0 : (∑ i∈Ico 238 242,runSpatial i)=2042271336 :=
  @append_run_cost 238 238 4 0 2042271336 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 242 4=true := by decide +kernel

private theorem checked4 : checkRuns 242 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 242 4=2228321187 := by decide +kernel

private theorem valid4 : checkRuns 238 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 238 246,runSpatial i)=4270592523 :=
  @append_run_cost 238 242 4 2042271336 2228321187 (by decide) paid0 word4

private theorem fast8 : fastRuns 246 4=true := by decide +kernel

private theorem checked8 : checkRuns 246 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 246 4=2137200430 := by decide +kernel

private theorem valid8 : checkRuns 238 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 238 250,runSpatial i)=6407792953 :=
  @append_run_cost 238 246 4 4270592523 2137200430 (by decide) paid4 word8

private theorem fast12 : fastRuns 250 4=true := by decide +kernel

private theorem checked12 : checkRuns 250 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 250 4=1998716478 := by decide +kernel

private theorem valid12 : checkRuns 238 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 238 254,runSpatial i)=8406509431 :=
  @append_run_cost 238 250 4 6407792953 1998716478 (by decide) paid8 word12

private theorem fast16 : fastRuns 254 4=true := by decide +kernel

private theorem checked16 : checkRuns 254 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 254 4=1916168821 := by decide +kernel

private theorem valid16 : checkRuns 238 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 238 258,runSpatial i)=10322678252 :=
  @append_run_cost 238 254 4 8406509431 1916168821 (by decide) paid12 word16

private theorem fast20 : fastRuns 258 4=true := by decide +kernel

private theorem checked20 : checkRuns 258 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 258 4=2012048626 := by decide +kernel

private theorem valid20 : checkRuns 238 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 238 262,runSpatial i)=12334726878 :=
  @append_run_cost 238 258 4 10322678252 2012048626 (by decide) paid16 word20

theorem checked_run_part7 : checkRuns 238 24=true := valid20

theorem paid_run_part7 : (∑ i∈Ico 238 262,runSpatial i)=12334726878 := paid20

#print axioms checked_run_part7
#print axioms paid_run_part7

end OppermannP2.D9Terminal.H704
