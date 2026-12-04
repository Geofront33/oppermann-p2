import OppermannP2.Analytic.D9RunTableFast817

namespace OppermannP2.D9Terminal.H817

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 275 4=true := by decide +kernel

private theorem checked0 : checkRuns 275 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 275 4=633182920 := by decide +kernel

private theorem valid0 : checkRuns 275 4=true := checked0

private theorem paid0 : (∑ i∈Ico 275 279,runSpatial i)=633182920 :=
  @append_run_cost 275 275 4 0 633182920 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 279 4=true := by decide +kernel

private theorem checked4 : checkRuns 279 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 279 4=711746868 := by decide +kernel

private theorem valid4 : checkRuns 275 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 275 283,runSpatial i)=1344929788 :=
  @append_run_cost 275 279 4 633182920 711746868 (by decide) paid0 word4

private theorem fast8 : fastRuns 283 4=true := by decide +kernel

private theorem checked8 : checkRuns 283 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 283 4=665283274 := by decide +kernel

private theorem valid8 : checkRuns 275 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 275 287,runSpatial i)=2010213062 :=
  @append_run_cost 275 283 4 1344929788 665283274 (by decide) paid4 word8

private theorem fast12 : fastRuns 287 4=true := by decide +kernel

private theorem checked12 : checkRuns 287 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 287 4=640260616 := by decide +kernel

private theorem valid12 : checkRuns 275 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 275 291,runSpatial i)=2650473678 :=
  @append_run_cost 275 287 4 2010213062 640260616 (by decide) paid8 word12

private theorem fast16 : fastRuns 291 4=true := by decide +kernel

private theorem checked16 : checkRuns 291 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 291 4=600569314 := by decide +kernel

private theorem valid16 : checkRuns 275 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 275 295,runSpatial i)=3251042992 :=
  @append_run_cost 275 291 4 2650473678 600569314 (by decide) paid12 word16

private theorem fast20 : fastRuns 295 4=true := by decide +kernel

private theorem checked20 : checkRuns 295 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 295 4=662839350 := by decide +kernel

private theorem valid20 : checkRuns 275 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 275 299,runSpatial i)=3913882342 :=
  @append_run_cost 275 295 4 3251042992 662839350 (by decide) paid16 word20

theorem checked_run_part8 : checkRuns 275 24=true := valid20

theorem paid_run_part8 : (∑ i∈Ico 275 299,runSpatial i)=3913882342 := paid20

#print axioms checked_run_part8
#print axioms paid_run_part8

end OppermannP2.D9Terminal.H817
