import OppermannP2.Analytic.D9RunTableFast851

namespace OppermannP2.D9Terminal.H851

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 181 4=true := by decide +kernel

private theorem checked0 : checkRuns 181 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 181 4=1254388502 := by decide +kernel

private theorem valid0 : checkRuns 181 4=true := checked0

private theorem paid0 : (∑ i∈Ico 181 185,runSpatial i)=1254388502 :=
  @append_run_cost 181 181 4 0 1254388502 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 185 4=true := by decide +kernel

private theorem checked4 : checkRuns 185 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 185 4=1282315161 := by decide +kernel

private theorem valid4 : checkRuns 181 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 181 189,runSpatial i)=2536703663 :=
  @append_run_cost 181 185 4 1254388502 1282315161 (by decide) paid0 word4

private theorem fast8 : fastRuns 189 4=true := by decide +kernel

private theorem checked8 : checkRuns 189 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 189 4=1477870676 := by decide +kernel

private theorem valid8 : checkRuns 181 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 181 193,runSpatial i)=4014574339 :=
  @append_run_cost 181 189 4 2536703663 1477870676 (by decide) paid4 word8

private theorem fast12 : fastRuns 193 4=true := by decide +kernel

private theorem checked12 : checkRuns 193 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 193 4=1521580949 := by decide +kernel

private theorem valid12 : checkRuns 181 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 181 197,runSpatial i)=5536155288 :=
  @append_run_cost 181 193 4 4014574339 1521580949 (by decide) paid8 word12

private theorem fast16 : fastRuns 197 4=true := by decide +kernel

private theorem checked16 : checkRuns 197 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 197 4=1751922440 := by decide +kernel

private theorem valid16 : checkRuns 181 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 181 201,runSpatial i)=7288077728 :=
  @append_run_cost 181 197 4 5536155288 1751922440 (by decide) paid12 word16

private theorem fast20 : fastRuns 201 4=true := by decide +kernel

private theorem checked20 : checkRuns 201 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 201 4=1814734818 := by decide +kernel

private theorem valid20 : checkRuns 181 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 181 205,runSpatial i)=9102812546 :=
  @append_run_cost 181 201 4 7288077728 1814734818 (by decide) paid16 word20

theorem checked_run_part4 : checkRuns 181 24=true := valid20

theorem paid_run_part4 : (∑ i∈Ico 181 205,runSpatial i)=9102812546 := paid20

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H851
