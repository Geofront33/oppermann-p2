import OppermannP2.Analytic.D9RunTableFast926Wide

namespace OppermannP2.D9Terminal.H926Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 333 4=true := by decide +kernel

private theorem checked0 : checkRuns 333 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 333 4=1597939564 := by decide +kernel

private theorem valid0 : checkRuns 333 4=true := checked0

private theorem paid0 : (∑ i∈Ico 333 337,runSpatial i)=1597939564 :=
  @append_run_cost 333 333 4 0 1597939564 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 337 4=true := by decide +kernel

private theorem checked4 : checkRuns 337 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 337 4=1563097435 := by decide +kernel

private theorem valid4 : checkRuns 333 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 333 341,runSpatial i)=3161036999 :=
  @append_run_cost 333 337 4 1597939564 1563097435 (by decide) paid0 word4

private theorem fast8 : fastRuns 341 4=true := by decide +kernel

private theorem checked8 : checkRuns 341 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 341 4=1457153438 := by decide +kernel

private theorem valid8 : checkRuns 333 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 333 345,runSpatial i)=4618190437 :=
  @append_run_cost 333 341 4 3161036999 1457153438 (by decide) paid4 word8

private theorem fast12 : fastRuns 345 4=true := by decide +kernel

private theorem checked12 : checkRuns 345 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 345 4=1622935054 := by decide +kernel

private theorem valid12 : checkRuns 333 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 333 349,runSpatial i)=6241125491 :=
  @append_run_cost 333 345 4 4618190437 1622935054 (by decide) paid8 word12

private theorem fast16 : fastRuns 349 4=true := by decide +kernel

private theorem checked16 : checkRuns 349 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 349 4=1981244381 := by decide +kernel

private theorem valid16 : checkRuns 333 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 333 353,runSpatial i)=8222369872 :=
  @append_run_cost 333 349 4 6241125491 1981244381 (by decide) paid12 word16

private theorem fast20 : fastRuns 353 4=true := by decide +kernel

private theorem checked20 : checkRuns 353 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 353 4=1807031743 := by decide +kernel

private theorem valid20 : checkRuns 333 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 333 357,runSpatial i)=10029401615 :=
  @append_run_cost 333 353 4 8222369872 1807031743 (by decide) paid16 word20

theorem checked_run_part10 : checkRuns 333 24=true := valid20

theorem paid_run_part10 : (∑ i∈Ico 333 357,runSpatial i)=10029401615 := paid20

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H926Wide
