import OppermannP2.Analytic.D9RunTableFast714

namespace OppermannP2.D9Terminal.H714

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 214 4=true := by decide +kernel

private theorem checked0 : checkRuns 214 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 214 4=2053729942 := by decide +kernel

private theorem valid0 : checkRuns 214 4=true := checked0

private theorem paid0 : (∑ i∈Ico 214 218,runSpatial i)=2053729942 :=
  @append_run_cost 214 214 4 0 2053729942 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 218 4=true := by decide +kernel

private theorem checked4 : checkRuns 218 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 218 4=2312279450 := by decide +kernel

private theorem valid4 : checkRuns 214 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 214 222,runSpatial i)=4366009392 :=
  @append_run_cost 214 218 4 2053729942 2312279450 (by decide) paid0 word4

private theorem fast8 : fastRuns 222 4=true := by decide +kernel

private theorem checked8 : checkRuns 222 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 222 4=2165297703 := by decide +kernel

private theorem valid8 : checkRuns 214 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 214 226,runSpatial i)=6531307095 :=
  @append_run_cost 214 222 4 4366009392 2165297703 (by decide) paid4 word8

private theorem fast12 : fastRuns 226 4=true := by decide +kernel

private theorem checked12 : checkRuns 226 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 226 4=2084897674 := by decide +kernel

private theorem valid12 : checkRuns 214 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 214 230,runSpatial i)=8616204769 :=
  @append_run_cost 214 226 4 6531307095 2084897674 (by decide) paid8 word12

private theorem fast16 : fastRuns 230 4=true := by decide +kernel

private theorem checked16 : checkRuns 230 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 230 4=1965741648 := by decide +kernel

private theorem valid16 : checkRuns 214 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 214 234,runSpatial i)=10581946417 :=
  @append_run_cost 214 230 4 8616204769 1965741648 (by decide) paid12 word16

private theorem fast20 : fastRuns 234 4=true := by decide +kernel

private theorem checked20 : checkRuns 234 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 234 4=1872662923 := by decide +kernel

private theorem valid20 : checkRuns 214 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 214 238,runSpatial i)=12454609340 :=
  @append_run_cost 214 234 4 10581946417 1872662923 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 214 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 214 238,runSpatial i)=12454609340 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H714
