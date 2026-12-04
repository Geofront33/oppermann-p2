import OppermannP2.Analytic.D9RunTableFast871

namespace OppermannP2.D9Terminal.H871

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 277 4=true := by decide +kernel

private theorem checked0 : checkRuns 277 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 277 4=1912238620 := by decide +kernel

private theorem valid0 : checkRuns 277 4=true := checked0

private theorem paid0 : (∑ i∈Ico 277 281,runSpatial i)=1912238620 :=
  @append_run_cost 277 277 4 0 1912238620 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 281 4=true := by decide +kernel

private theorem checked4 : checkRuns 281 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 281 4=2398436499 := by decide +kernel

private theorem valid4 : checkRuns 277 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 277 285,runSpatial i)=4310675119 :=
  @append_run_cost 277 281 4 1912238620 2398436499 (by decide) paid0 word4

private theorem fast8 : fastRuns 285 4=true := by decide +kernel

private theorem checked8 : checkRuns 285 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 285 4=2315057942 := by decide +kernel

private theorem valid8 : checkRuns 277 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 277 289,runSpatial i)=6625733061 :=
  @append_run_cost 277 285 4 4310675119 2315057942 (by decide) paid4 word8

private theorem fast12 : fastRuns 289 4=true := by decide +kernel

private theorem checked12 : checkRuns 289 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 289 4=1936159756 := by decide +kernel

private theorem valid12 : checkRuns 277 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 277 293,runSpatial i)=8561892817 :=
  @append_run_cost 277 289 4 6625733061 1936159756 (by decide) paid8 word12

private theorem fast16 : fastRuns 293 4=true := by decide +kernel

private theorem checked16 : checkRuns 293 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 293 4=1968104213 := by decide +kernel

private theorem valid16 : checkRuns 277 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 277 297,runSpatial i)=10529997030 :=
  @append_run_cost 277 293 4 8561892817 1968104213 (by decide) paid12 word16

private theorem fast20 : fastRuns 297 4=true := by decide +kernel

private theorem checked20 : checkRuns 297 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 297 4=1387867597 := by decide +kernel

private theorem valid20 : checkRuns 277 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 277 301,runSpatial i)=11917864627 :=
  @append_run_cost 277 297 4 10529997030 1387867597 (by decide) paid16 word20

theorem checked_run_part8 : checkRuns 277 24=true := valid20

theorem paid_run_part8 : (∑ i∈Ico 277 301,runSpatial i)=11917864627 := paid20

#print axioms checked_run_part8
#print axioms paid_run_part8

end OppermannP2.D9Terminal.H871
