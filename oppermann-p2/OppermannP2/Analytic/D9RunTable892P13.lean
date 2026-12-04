import OppermannP2.Analytic.D9RunTableFast892

namespace OppermannP2.D9Terminal.H892

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 397 4=true := by decide +kernel

private theorem checked0 : checkRuns 397 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 397 4=4689973017 := by decide +kernel

private theorem valid0 : checkRuns 397 4=true := checked0

private theorem paid0 : (∑ i∈Ico 397 401,runSpatial i)=4689973017 :=
  @append_run_cost 397 397 4 0 4689973017 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 401 4=true := by decide +kernel

private theorem checked4 : checkRuns 401 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 401 4=4658961373 := by decide +kernel

private theorem valid4 : checkRuns 397 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 397 405,runSpatial i)=9348934390 :=
  @append_run_cost 397 401 4 4689973017 4658961373 (by decide) paid0 word4

private theorem fast8 : fastRuns 405 4=true := by decide +kernel

private theorem checked8 : checkRuns 405 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 405 4=6525583028 := by decide +kernel

private theorem valid8 : checkRuns 397 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 397 409,runSpatial i)=15874517418 :=
  @append_run_cost 397 405 4 9348934390 6525583028 (by decide) paid4 word8

private theorem fast12 : fastRuns 409 4=true := by decide +kernel

private theorem checked12 : checkRuns 409 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 409 4=7163882900 := by decide +kernel

private theorem valid12 : checkRuns 397 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 397 413,runSpatial i)=23038400318 :=
  @append_run_cost 397 409 4 15874517418 7163882900 (by decide) paid8 word12

private theorem fast16 : fastRuns 413 4=true := by decide +kernel

private theorem checked16 : checkRuns 413 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 413 4=7131968274 := by decide +kernel

private theorem valid16 : checkRuns 397 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 397 417,runSpatial i)=30170368592 :=
  @append_run_cost 397 413 4 23038400318 7131968274 (by decide) paid12 word16

private theorem fast20 : fastRuns 417 2=true := by decide +kernel

private theorem checked20 : checkRuns 417 2=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 417 2=3684184548 := by decide +kernel

private theorem valid20 : checkRuns 397 22=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 397 419,runSpatial i)=33854553140 :=
  @append_run_cost 397 417 2 30170368592 3684184548 (by decide) paid16 word20

theorem checked_run_part13 : checkRuns 397 22=true := valid20

theorem paid_run_part13 : (∑ i∈Ico 397 419,runSpatial i)=33854553140 := paid20

#print axioms checked_run_part13
#print axioms paid_run_part13

end OppermannP2.D9Terminal.H892
