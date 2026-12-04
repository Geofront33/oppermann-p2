import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 324 4=true := by decide +kernel

private theorem checked0 : checkRuns 324 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 324 4=478101213 := by decide +kernel

private theorem valid0 : checkRuns 324 4=true := checked0

private theorem paid0 : (∑ i∈Ico 324 328,runSpatial i)=478101213 :=
  @append_run_cost 324 324 4 0 478101213 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 328 4=true := by decide +kernel

private theorem checked4 : checkRuns 328 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 328 4=545020929 := by decide +kernel

private theorem valid4 : checkRuns 324 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 324 332,runSpatial i)=1023122142 :=
  @append_run_cost 324 328 4 478101213 545020929 (by decide) paid0 word4

private theorem fast8 : fastRuns 332 4=true := by decide +kernel

private theorem checked8 : checkRuns 332 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 332 4=631893255 := by decide +kernel

private theorem valid8 : checkRuns 324 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 324 336,runSpatial i)=1655015397 :=
  @append_run_cost 324 332 4 1023122142 631893255 (by decide) paid4 word8

private theorem fast12 : fastRuns 336 4=true := by decide +kernel

private theorem checked12 : checkRuns 336 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 336 4=858597027 := by decide +kernel

private theorem valid12 : checkRuns 324 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 324 340,runSpatial i)=2513612424 :=
  @append_run_cost 324 336 4 1655015397 858597027 (by decide) paid8 word12

private theorem fast16 : fastRuns 340 4=true := by decide +kernel

private theorem checked16 : checkRuns 340 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 340 4=1007739320 := by decide +kernel

private theorem valid16 : checkRuns 324 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 324 344,runSpatial i)=3521351744 :=
  @append_run_cost 324 340 4 2513612424 1007739320 (by decide) paid12 word16

private theorem fast20 : fastRuns 344 4=true := by decide +kernel

private theorem checked20 : checkRuns 344 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 344 4=996148452 := by decide +kernel

private theorem valid20 : checkRuns 324 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 324 348,runSpatial i)=4517500196 :=
  @append_run_cost 324 344 4 3521351744 996148452 (by decide) paid16 word20

theorem checked_run_part10 : checkRuns 324 24=true := valid20

theorem paid_run_part10 : (∑ i∈Ico 324 348,runSpatial i)=4517500196 := paid20

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H836
