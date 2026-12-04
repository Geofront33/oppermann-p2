import OppermannP2.Analytic.D9RunTableFast941Wide

namespace OppermannP2.D9Terminal.H941Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 285 4=true := by decide +kernel

private theorem checked0 : checkRuns 285 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 285 4=2870022245 := by decide +kernel

private theorem valid0 : checkRuns 285 4=true := checked0

private theorem paid0 : (∑ i∈Ico 285 289,runSpatial i)=2870022245 :=
  @append_run_cost 285 285 4 0 2870022245 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 289 4=true := by decide +kernel

private theorem checked4 : checkRuns 289 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 289 4=2716316075 := by decide +kernel

private theorem valid4 : checkRuns 285 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 285 293,runSpatial i)=5586338320 :=
  @append_run_cost 285 289 4 2870022245 2716316075 (by decide) paid0 word4

private theorem fast8 : fastRuns 293 4=true := by decide +kernel

private theorem checked8 : checkRuns 293 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 293 4=2619114526 := by decide +kernel

private theorem valid8 : checkRuns 285 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 285 297,runSpatial i)=8205452846 :=
  @append_run_cost 285 293 4 5586338320 2619114526 (by decide) paid4 word8

private theorem fast12 : fastRuns 297 4=true := by decide +kernel

private theorem checked12 : checkRuns 297 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 297 4=2553445891 := by decide +kernel

private theorem valid12 : checkRuns 285 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 285 301,runSpatial i)=10758898737 :=
  @append_run_cost 285 297 4 8205452846 2553445891 (by decide) paid8 word12

private theorem fast16 : fastRuns 301 4=true := by decide +kernel

private theorem checked16 : checkRuns 301 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 301 4=2462030486 := by decide +kernel

private theorem valid16 : checkRuns 285 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 285 305,runSpatial i)=13220929223 :=
  @append_run_cost 285 301 4 10758898737 2462030486 (by decide) paid12 word16

private theorem fast20 : fastRuns 305 4=true := by decide +kernel

private theorem checked20 : checkRuns 305 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 305 4=3041870485 := by decide +kernel

private theorem valid20 : checkRuns 285 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 285 309,runSpatial i)=16262799708 :=
  @append_run_cost 285 305 4 13220929223 3041870485 (by decide) paid16 word20

theorem checked_run_part8 : checkRuns 285 24=true := valid20

theorem paid_run_part8 : (∑ i∈Ico 285 309,runSpatial i)=16262799708 := paid20

#print axioms checked_run_part8
#print axioms paid_run_part8

end OppermannP2.D9Terminal.H941Wide
