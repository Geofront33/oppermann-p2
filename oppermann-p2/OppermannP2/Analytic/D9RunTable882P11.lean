import OppermannP2.Analytic.D9RunTableFast882

namespace OppermannP2.D9Terminal.H882

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 349 4=true := by decide +kernel

private theorem checked0 : checkRuns 349 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 349 4=1673867196 := by decide +kernel

private theorem valid0 : checkRuns 349 4=true := checked0

private theorem paid0 : (∑ i∈Ico 349 353,runSpatial i)=1673867196 :=
  @append_run_cost 349 349 4 0 1673867196 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 353 4=true := by decide +kernel

private theorem checked4 : checkRuns 353 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 353 4=2018364849 := by decide +kernel

private theorem valid4 : checkRuns 349 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 349 357,runSpatial i)=3692232045 :=
  @append_run_cost 349 353 4 1673867196 2018364849 (by decide) paid0 word4

private theorem fast8 : fastRuns 357 4=true := by decide +kernel

private theorem checked8 : checkRuns 357 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 357 4=2775464419 := by decide +kernel

private theorem valid8 : checkRuns 349 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 349 361,runSpatial i)=6467696464 :=
  @append_run_cost 349 357 4 3692232045 2775464419 (by decide) paid4 word8

private theorem fast12 : fastRuns 361 4=true := by decide +kernel

private theorem checked12 : checkRuns 361 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 361 4=2435594411 := by decide +kernel

private theorem valid12 : checkRuns 349 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 349 365,runSpatial i)=8903290875 :=
  @append_run_cost 349 361 4 6467696464 2435594411 (by decide) paid8 word12

private theorem fast16 : fastRuns 365 4=true := by decide +kernel

private theorem checked16 : checkRuns 365 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 365 4=2544144257 := by decide +kernel

private theorem valid16 : checkRuns 349 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 349 369,runSpatial i)=11447435132 :=
  @append_run_cost 349 365 4 8903290875 2544144257 (by decide) paid12 word16

private theorem fast20 : fastRuns 369 4=true := by decide +kernel

private theorem checked20 : checkRuns 369 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 369 4=3609535061 := by decide +kernel

private theorem valid20 : checkRuns 349 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 349 373,runSpatial i)=15056970193 :=
  @append_run_cost 349 369 4 11447435132 3609535061 (by decide) paid16 word20

theorem checked_run_part11 : checkRuns 349 24=true := valid20

theorem paid_run_part11 : (∑ i∈Ico 349 373,runSpatial i)=15056970193 := paid20

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H882
