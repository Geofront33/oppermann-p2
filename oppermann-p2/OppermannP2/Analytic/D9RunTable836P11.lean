import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 348 4=true := by decide +kernel

private theorem checked0 : checkRuns 348 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 348 4=984398388 := by decide +kernel

private theorem valid0 : checkRuns 348 4=true := checked0

private theorem paid0 : (∑ i∈Ico 348 352,runSpatial i)=984398388 :=
  @append_run_cost 348 348 4 0 984398388 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 352 4=true := by decide +kernel

private theorem checked4 : checkRuns 352 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 352 4=1073666400 := by decide +kernel

private theorem valid4 : checkRuns 348 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 348 356,runSpatial i)=2058064788 :=
  @append_run_cost 348 352 4 984398388 1073666400 (by decide) paid0 word4

private theorem fast8 : fastRuns 356 4=true := by decide +kernel

private theorem checked8 : checkRuns 356 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 356 4=1352716023 := by decide +kernel

private theorem valid8 : checkRuns 348 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 348 360,runSpatial i)=3410780811 :=
  @append_run_cost 348 356 4 2058064788 1352716023 (by decide) paid4 word8

private theorem fast12 : fastRuns 360 4=true := by decide +kernel

private theorem checked12 : checkRuns 360 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 360 4=1337272771 := by decide +kernel

private theorem valid12 : checkRuns 348 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 348 364,runSpatial i)=4748053582 :=
  @append_run_cost 348 360 4 3410780811 1337272771 (by decide) paid8 word12

private theorem fast16 : fastRuns 364 4=true := by decide +kernel

private theorem checked16 : checkRuns 364 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 364 4=1329551922 := by decide +kernel

private theorem valid16 : checkRuns 348 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 348 368,runSpatial i)=6077605504 :=
  @append_run_cost 348 364 4 4748053582 1329551922 (by decide) paid12 word16

private theorem fast20 : fastRuns 368 4=true := by decide +kernel

private theorem checked20 : checkRuns 368 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 368 4=1711646273 := by decide +kernel

private theorem valid20 : checkRuns 348 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 348 372,runSpatial i)=7789251777 :=
  @append_run_cost 348 368 4 6077605504 1711646273 (by decide) paid16 word20

theorem checked_run_part11 : checkRuns 348 24=true := valid20

theorem paid_run_part11 : (∑ i∈Ico 348 372,runSpatial i)=7789251777 := paid20

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H836
