import OppermannP2.Analytic.D9RunTableFast810

namespace OppermannP2.D9Terminal.H810

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 251 4=true := by decide +kernel

private theorem checked0 : checkRuns 251 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 251 4=1537590040 := by decide +kernel

private theorem valid0 : checkRuns 251 4=true := checked0

private theorem paid0 : (∑ i∈Ico 251 255,runSpatial i)=1537590040 :=
  @append_run_cost 251 251 4 0 1537590040 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 255 4=true := by decide +kernel

private theorem checked4 : checkRuns 255 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 255 4=1733624300 := by decide +kernel

private theorem valid4 : checkRuns 251 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 251 259,runSpatial i)=3271214340 :=
  @append_run_cost 251 255 4 1537590040 1733624300 (by decide) paid0 word4

private theorem fast8 : fastRuns 259 4=true := by decide +kernel

private theorem checked8 : checkRuns 259 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 259 4=1617475111 := by decide +kernel

private theorem valid8 : checkRuns 251 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 251 263,runSpatial i)=4888689451 :=
  @append_run_cost 251 259 4 3271214340 1617475111 (by decide) paid4 word8

private theorem fast12 : fastRuns 263 4=true := by decide +kernel

private theorem checked12 : checkRuns 263 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 263 4=1576441236 := by decide +kernel

private theorem valid12 : checkRuns 251 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 251 267,runSpatial i)=6465130687 :=
  @append_run_cost 251 263 4 4888689451 1576441236 (by decide) paid8 word12

private theorem fast16 : fastRuns 267 4=true := by decide +kernel

private theorem checked16 : checkRuns 267 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 267 4=1475022339 := by decide +kernel

private theorem valid16 : checkRuns 251 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 251 271,runSpatial i)=7940153026 :=
  @append_run_cost 251 267 4 6465130687 1475022339 (by decide) paid12 word16

private theorem fast20 : fastRuns 271 4=true := by decide +kernel

private theorem checked20 : checkRuns 271 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 271 4=1644055088 := by decide +kernel

private theorem valid20 : checkRuns 251 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 251 275,runSpatial i)=9584208114 :=
  @append_run_cost 251 271 4 7940153026 1644055088 (by decide) paid16 word20

theorem checked_run_part7 : checkRuns 251 24=true := valid20

theorem paid_run_part7 : (∑ i∈Ico 251 275,runSpatial i)=9584208114 := paid20

#print axioms checked_run_part7
#print axioms paid_run_part7

end OppermannP2.D9Terminal.H810
