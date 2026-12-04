import OppermannP2.Analytic.D9RunTableFast871

namespace OppermannP2.D9Terminal.H871

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 229 4=true := by decide +kernel

private theorem checked0 : checkRuns 229 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 229 4=1949910382 := by decide +kernel

private theorem valid0 : checkRuns 229 4=true := checked0

private theorem paid0 : (∑ i∈Ico 229 233,runSpatial i)=1949910382 :=
  @append_run_cost 229 229 4 0 1949910382 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 233 4=true := by decide +kernel

private theorem checked4 : checkRuns 233 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 233 4=2335392344 := by decide +kernel

private theorem valid4 : checkRuns 229 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 229 237,runSpatial i)=4285302726 :=
  @append_run_cost 229 233 4 1949910382 2335392344 (by decide) paid0 word4

private theorem fast8 : fastRuns 237 4=true := by decide +kernel

private theorem checked8 : checkRuns 237 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 237 4=1915247296 := by decide +kernel

private theorem valid8 : checkRuns 229 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 229 241,runSpatial i)=6200550022 :=
  @append_run_cost 229 237 4 4285302726 1915247296 (by decide) paid4 word8

private theorem fast12 : fastRuns 241 4=true := by decide +kernel

private theorem checked12 : checkRuns 241 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 241 4=2493387971 := by decide +kernel

private theorem valid12 : checkRuns 229 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 229 245,runSpatial i)=8693937993 :=
  @append_run_cost 229 241 4 6200550022 2493387971 (by decide) paid8 word12

private theorem fast16 : fastRuns 245 4=true := by decide +kernel

private theorem checked16 : checkRuns 245 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 245 4=2349643437 := by decide +kernel

private theorem valid16 : checkRuns 229 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 229 249,runSpatial i)=11043581430 :=
  @append_run_cost 229 245 4 8693937993 2349643437 (by decide) paid12 word16

private theorem fast20 : fastRuns 249 4=true := by decide +kernel

private theorem checked20 : checkRuns 249 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 249 4=2608499175 := by decide +kernel

private theorem valid20 : checkRuns 229 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 229 253,runSpatial i)=13652080605 :=
  @append_run_cost 229 249 4 11043581430 2608499175 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 229 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 229 253,runSpatial i)=13652080605 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H871
