import OppermannP2.Analytic.D9RunTableFast851

namespace OppermannP2.D9Terminal.H851

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 349 4=true := by decide +kernel

private theorem checked0 : checkRuns 349 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 349 4=2740145406 := by decide +kernel

private theorem valid0 : checkRuns 349 4=true := checked0

private theorem paid0 : (∑ i∈Ico 349 353,runSpatial i)=2740145406 :=
  @append_run_cost 349 349 4 0 2740145406 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 353 4=true := by decide +kernel

private theorem checked4 : checkRuns 353 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 353 4=2707464962 := by decide +kernel

private theorem valid4 : checkRuns 349 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 349 357,runSpatial i)=5447610368 :=
  @append_run_cost 349 353 4 2740145406 2707464962 (by decide) paid0 word4

private theorem fast8 : fastRuns 357 4=true := by decide +kernel

private theorem checked8 : checkRuns 357 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 357 4=2673707203 := by decide +kernel

private theorem valid8 : checkRuns 349 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 349 361,runSpatial i)=8121317571 :=
  @append_run_cost 349 357 4 5447610368 2673707203 (by decide) paid4 word8

private theorem fast12 : fastRuns 361 4=true := by decide +kernel

private theorem checked12 : checkRuns 361 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 361 4=2899477554 := by decide +kernel

private theorem valid12 : checkRuns 349 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 349 365,runSpatial i)=11020795125 :=
  @append_run_cost 349 361 4 8121317571 2899477554 (by decide) paid8 word12

private theorem fast16 : fastRuns 365 4=true := by decide +kernel

private theorem checked16 : checkRuns 365 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 365 4=3642615728 := by decide +kernel

private theorem valid16 : checkRuns 349 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 349 369,runSpatial i)=14663410853 :=
  @append_run_cost 349 365 4 11020795125 3642615728 (by decide) paid12 word16

private theorem fast20 : fastRuns 369 4=true := by decide +kernel

private theorem checked20 : checkRuns 369 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 369 4=3594414857 := by decide +kernel

private theorem valid20 : checkRuns 349 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 349 373,runSpatial i)=18257825710 :=
  @append_run_cost 349 369 4 14663410853 3594414857 (by decide) paid16 word20

theorem checked_run_part11 : checkRuns 349 24=true := valid20

theorem paid_run_part11 : (∑ i∈Ico 349 373,runSpatial i)=18257825710 := paid20

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H851
