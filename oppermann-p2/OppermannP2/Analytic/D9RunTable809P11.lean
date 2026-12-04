import OppermannP2.Analytic.D9RunTableFast809

namespace OppermannP2.D9Terminal.H809

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 347 4=true := by decide +kernel

private theorem checked0 : checkRuns 347 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 347 4=3993279750 := by decide +kernel

private theorem valid0 : checkRuns 347 4=true := checked0

private theorem paid0 : (∑ i∈Ico 347 351,runSpatial i)=3993279750 :=
  @append_run_cost 347 347 4 0 3993279750 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 351 4=true := by decide +kernel

private theorem checked4 : checkRuns 351 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 351 4=4367043367 := by decide +kernel

private theorem valid4 : checkRuns 347 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 347 355,runSpatial i)=8360323117 :=
  @append_run_cost 347 351 4 3993279750 4367043367 (by decide) paid0 word4

private theorem fast8 : fastRuns 355 4=true := by decide +kernel

private theorem checked8 : checkRuns 355 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 355 4=5515485183 := by decide +kernel

private theorem valid8 : checkRuns 347 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 347 359,runSpatial i)=13875808300 :=
  @append_run_cost 347 355 4 8360323117 5515485183 (by decide) paid4 word8

private theorem fast12 : fastRuns 359 4=true := by decide +kernel

private theorem checked12 : checkRuns 359 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 359 4=5492182301 := by decide +kernel

private theorem valid12 : checkRuns 347 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 347 363,runSpatial i)=19367990601 :=
  @append_run_cost 347 359 4 13875808300 5492182301 (by decide) paid8 word12

private theorem fast16 : fastRuns 363 4=true := by decide +kernel

private theorem checked16 : checkRuns 363 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 363 4=6637142607 := by decide +kernel

private theorem valid16 : checkRuns 347 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 347 367,runSpatial i)=26005133208 :=
  @append_run_cost 347 363 4 19367990601 6637142607 (by decide) paid12 word16

private theorem fast20 : fastRuns 367 4=true := by decide +kernel

private theorem checked20 : checkRuns 367 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 367 4=7715063913 := by decide +kernel

private theorem valid20 : checkRuns 347 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 347 371,runSpatial i)=33720197121 :=
  @append_run_cost 347 367 4 26005133208 7715063913 (by decide) paid16 word20

theorem checked_run_part11 : checkRuns 347 24=true := valid20

theorem paid_run_part11 : (∑ i∈Ico 347 371,runSpatial i)=33720197121 := paid20

#print axioms checked_run_part11
#print axioms paid_run_part11

end OppermannP2.D9Terminal.H809
