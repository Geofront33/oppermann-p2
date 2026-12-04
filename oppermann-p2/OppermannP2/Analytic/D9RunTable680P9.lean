import OppermannP2.Analytic.D9RunTableFast680

namespace OppermannP2.D9Terminal.H680

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 286 4=true := by decide +kernel

private theorem checked0 : checkRuns 286 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 286 4=3321936580 := by decide +kernel

private theorem valid0 : checkRuns 286 4=true := checked0

private theorem paid0 : (∑ i∈Ico 286 290,runSpatial i)=3321936580 :=
  @append_run_cost 286 286 4 0 3321936580 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 290 4=true := by decide +kernel

private theorem checked4 : checkRuns 290 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 290 4=4163444409 := by decide +kernel

private theorem valid4 : checkRuns 286 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 286 294,runSpatial i)=7485380989 :=
  @append_run_cost 286 290 4 3321936580 4163444409 (by decide) paid0 word4

private theorem fast8 : fastRuns 294 4=true := by decide +kernel

private theorem checked8 : checkRuns 294 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 294 4=4116638151 := by decide +kernel

private theorem valid8 : checkRuns 286 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 286 298,runSpatial i)=11602019140 :=
  @append_run_cost 286 294 4 7485380989 4116638151 (by decide) paid4 word8

private theorem fast12 : fastRuns 298 4=true := by decide +kernel

private theorem checked12 : checkRuns 298 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 298 4=4933653515 := by decide +kernel

private theorem valid12 : checkRuns 286 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 286 302,runSpatial i)=16535672655 :=
  @append_run_cost 286 298 4 11602019140 4933653515 (by decide) paid8 word12

private theorem fast16 : fastRuns 302 4=true := by decide +kernel

private theorem checked16 : checkRuns 302 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 302 4=5686139232 := by decide +kernel

private theorem valid16 : checkRuns 286 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 286 306,runSpatial i)=22221811887 :=
  @append_run_cost 286 302 4 16535672655 5686139232 (by decide) paid12 word16

private theorem fast20 : fastRuns 306 4=true := by decide +kernel

private theorem checked20 : checkRuns 306 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 306 4=5661437178 := by decide +kernel

private theorem valid20 : checkRuns 286 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 286 310,runSpatial i)=27883249065 :=
  @append_run_cost 286 306 4 22221811887 5661437178 (by decide) paid16 word20

theorem checked_run_part9 : checkRuns 286 24=true := valid20

theorem paid_run_part9 : (∑ i∈Ico 286 310,runSpatial i)=27883249065 := paid20

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H680
