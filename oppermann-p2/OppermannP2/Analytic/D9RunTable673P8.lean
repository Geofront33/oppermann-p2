import OppermannP2.Analytic.D9RunTableFast673

namespace OppermannP2.D9Terminal.H673

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 262 4=true := by decide +kernel

private theorem checked0 : checkRuns 262 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 262 4=1307533887 := by decide +kernel

private theorem valid0 : checkRuns 262 4=true := checked0

private theorem paid0 : (∑ i∈Ico 262 266,runSpatial i)=1307533887 :=
  @append_run_cost 262 262 4 0 1307533887 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 266 4=true := by decide +kernel

private theorem checked4 : checkRuns 266 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 266 4=1667433421 := by decide +kernel

private theorem valid4 : checkRuns 262 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 262 270,runSpatial i)=2974967308 :=
  @append_run_cost 262 266 4 1307533887 1667433421 (by decide) paid0 word4

private theorem fast8 : fastRuns 270 4=true := by decide +kernel

private theorem checked8 : checkRuns 270 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 270 4=2394826246 := by decide +kernel

private theorem valid8 : checkRuns 262 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 262 274,runSpatial i)=5369793554 :=
  @append_run_cost 262 270 4 2974967308 2394826246 (by decide) paid4 word8

private theorem fast12 : fastRuns 274 4=true := by decide +kernel

private theorem checked12 : checkRuns 274 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 274 4=2287620265 := by decide +kernel

private theorem valid12 : checkRuns 262 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 262 278,runSpatial i)=7657413819 :=
  @append_run_cost 262 274 4 5369793554 2287620265 (by decide) paid8 word12

private theorem fast16 : fastRuns 278 4=true := by decide +kernel

private theorem checked16 : checkRuns 278 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 278 4=3160682909 := by decide +kernel

private theorem valid16 : checkRuns 262 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 262 282,runSpatial i)=10818096728 :=
  @append_run_cost 262 278 4 7657413819 3160682909 (by decide) paid12 word16

private theorem fast20 : fastRuns 282 4=true := by decide +kernel

private theorem checked20 : checkRuns 282 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 282 4=3134241517 := by decide +kernel

private theorem valid20 : checkRuns 262 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 262 286,runSpatial i)=13952338245 :=
  @append_run_cost 262 282 4 10818096728 3134241517 (by decide) paid16 word20

theorem checked_run_part8 : checkRuns 262 24=true := valid20

theorem paid_run_part8 : (∑ i∈Ico 262 286,runSpatial i)=13952338245 := paid20

#print axioms checked_run_part8
#print axioms paid_run_part8

end OppermannP2.D9Terminal.H673
