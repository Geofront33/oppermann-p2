import OppermannP2.Analytic.D9RunTableFast1067Wide

namespace OppermannP2.D9Terminal.H1067Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 477 4=true := by decide +kernel

private theorem checked0 : checkRuns 477 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 477 4=2468841531 := by decide +kernel

private theorem valid0 : checkRuns 477 4=true := checked0

private theorem paid0 : (∑ i∈Ico 477 481,runSpatial i)=2468841531 :=
  @append_run_cost 477 477 4 0 2468841531 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 481 4=true := by decide +kernel

private theorem checked4 : checkRuns 481 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 481 4=2594349330 := by decide +kernel

private theorem valid4 : checkRuns 477 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 477 485,runSpatial i)=5063190861 :=
  @append_run_cost 477 481 4 2468841531 2594349330 (by decide) paid0 word4

private theorem fast8 : fastRuns 485 4=true := by decide +kernel

private theorem checked8 : checkRuns 485 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 485 4=2589534039 := by decide +kernel

private theorem valid8 : checkRuns 477 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 477 489,runSpatial i)=7652724900 :=
  @append_run_cost 477 485 4 5063190861 2589534039 (by decide) paid4 word8

private theorem fast12 : fastRuns 489 4=true := by decide +kernel

private theorem checked12 : checkRuns 489 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 489 4=3044916697 := by decide +kernel

private theorem valid12 : checkRuns 477 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 477 493,runSpatial i)=10697641597 :=
  @append_run_cost 477 489 4 7652724900 3044916697 (by decide) paid8 word12

private theorem fast16 : fastRuns 493 4=true := by decide +kernel

private theorem checked16 : checkRuns 493 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 493 4=3597911182 := by decide +kernel

private theorem valid16 : checkRuns 477 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 477 497,runSpatial i)=14295552779 :=
  @append_run_cost 477 493 4 10697641597 3597911182 (by decide) paid12 word16

private theorem fast20 : fastRuns 497 4=true := by decide +kernel

private theorem checked20 : checkRuns 497 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 497 4=3617982097 := by decide +kernel

private theorem valid20 : checkRuns 477 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 477 501,runSpatial i)=17913534876 :=
  @append_run_cost 477 497 4 14295552779 3617982097 (by decide) paid16 word20

theorem checked_run_part16 : checkRuns 477 24=true := valid20

theorem paid_run_part16 : (∑ i∈Ico 477 501,runSpatial i)=17913534876 := paid20

#print axioms checked_run_part16
#print axioms paid_run_part16

end OppermannP2.D9Terminal.H1067Wide
