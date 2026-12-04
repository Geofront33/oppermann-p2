import OppermannP2.Analytic.D9RunTableFast956Wide

namespace OppermannP2.D9Terminal.H956Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 261 4=true := by decide +kernel

private theorem checked0 : checkRuns 261 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 261 4=2424778185 := by decide +kernel

private theorem valid0 : checkRuns 261 4=true := checked0

private theorem paid0 : (∑ i∈Ico 261 265,runSpatial i)=2424778185 :=
  @append_run_cost 261 261 4 0 2424778185 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 265 4=true := by decide +kernel

private theorem checked4 : checkRuns 265 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 265 4=2293377903 := by decide +kernel

private theorem valid4 : checkRuns 261 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 261 269,runSpatial i)=4718156088 :=
  @append_run_cost 261 265 4 2424778185 2293377903 (by decide) paid0 word4

private theorem fast8 : fastRuns 269 4=true := by decide +kernel

private theorem checked8 : checkRuns 269 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 269 4=2582233004 := by decide +kernel

private theorem valid8 : checkRuns 261 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 261 273,runSpatial i)=7300389092 :=
  @append_run_cost 261 269 4 4718156088 2582233004 (by decide) paid4 word8

private theorem fast12 : fastRuns 273 4=true := by decide +kernel

private theorem checked12 : checkRuns 273 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 273 4=2793090887 := by decide +kernel

private theorem valid12 : checkRuns 261 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 261 277,runSpatial i)=10093479979 :=
  @append_run_cost 261 273 4 7300389092 2793090887 (by decide) paid8 word12

private theorem fast16 : fastRuns 277 4=true := by decide +kernel

private theorem checked16 : checkRuns 277 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 277 4=2720288535 := by decide +kernel

private theorem valid16 : checkRuns 261 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 261 281,runSpatial i)=12813768514 :=
  @append_run_cost 261 277 4 10093479979 2720288535 (by decide) paid12 word16

private theorem fast20 : fastRuns 281 4=true := by decide +kernel

private theorem checked20 : checkRuns 281 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 281 4=2531489110 := by decide +kernel

private theorem valid20 : checkRuns 261 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 261 285,runSpatial i)=15345257624 :=
  @append_run_cost 261 281 4 12813768514 2531489110 (by decide) paid16 word20

theorem checked_run_part7 : checkRuns 261 24=true := valid20

theorem paid_run_part7 : (∑ i∈Ico 261 285,runSpatial i)=15345257624 := paid20

#print axioms checked_run_part7
#print axioms paid_run_part7

end OppermannP2.D9Terminal.H956Wide
