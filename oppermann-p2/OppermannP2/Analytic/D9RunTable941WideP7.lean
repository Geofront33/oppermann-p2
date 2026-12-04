import OppermannP2.Analytic.D9RunTableFast941Wide

namespace OppermannP2.D9Terminal.H941Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 261 4=true := by decide +kernel

private theorem checked0 : checkRuns 261 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 261 4=1826791222 := by decide +kernel

private theorem valid0 : checkRuns 261 4=true := checked0

private theorem paid0 : (∑ i∈Ico 261 265,runSpatial i)=1826791222 :=
  @append_run_cost 261 261 4 0 1826791222 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 265 4=true := by decide +kernel

private theorem checked4 : checkRuns 265 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 265 4=2284038006 := by decide +kernel

private theorem valid4 : checkRuns 261 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 261 269,runSpatial i)=4110829228 :=
  @append_run_cost 261 265 4 1826791222 2284038006 (by decide) paid0 word4

private theorem fast8 : fastRuns 269 4=true := by decide +kernel

private theorem checked8 : checkRuns 269 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 269 4=2576505034 := by decide +kernel

private theorem valid8 : checkRuns 261 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 261 273,runSpatial i)=6687334262 :=
  @append_run_cost 261 269 4 4110829228 2576505034 (by decide) paid4 word8

private theorem fast12 : fastRuns 273 4=true := by decide +kernel

private theorem checked12 : checkRuns 273 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 273 4=2422785641 := by decide +kernel

private theorem valid12 : checkRuns 261 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 261 277,runSpatial i)=9110119903 :=
  @append_run_cost 261 273 4 6687334262 2422785641 (by decide) paid8 word12

private theorem fast16 : fastRuns 277 4=true := by decide +kernel

private theorem checked16 : checkRuns 277 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 277 4=2367887561 := by decide +kernel

private theorem valid16 : checkRuns 261 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 261 281,runSpatial i)=11478007464 :=
  @append_run_cost 261 277 4 9110119903 2367887561 (by decide) paid12 word16

private theorem fast20 : fastRuns 281 4=true := by decide +kernel

private theorem checked20 : checkRuns 281 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 281 4=2223498769 := by decide +kernel

private theorem valid20 : checkRuns 261 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 261 285,runSpatial i)=13701506233 :=
  @append_run_cost 261 281 4 11478007464 2223498769 (by decide) paid16 word20

theorem checked_run_part7 : checkRuns 261 24=true := valid20

theorem paid_run_part7 : (∑ i∈Ico 261 285,runSpatial i)=13701506233 := paid20

#print axioms checked_run_part7
#print axioms paid_run_part7

end OppermannP2.D9Terminal.H941Wide
