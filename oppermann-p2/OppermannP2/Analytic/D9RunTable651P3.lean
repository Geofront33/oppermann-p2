import OppermannP2.Analytic.D9RunTableFast651

namespace OppermannP2.D9Terminal.H651

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 142 4=true := by decide +kernel

private theorem checked0 : checkRuns 142 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 142 4=2291194253 := by decide +kernel

private theorem valid0 : checkRuns 142 4=true := checked0

private theorem paid0 : (∑ i∈Ico 142 146,runSpatial i)=2291194253 :=
  @append_run_cost 142 142 4 0 2291194253 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 146 4=true := by decide +kernel

private theorem checked4 : checkRuns 146 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 146 4=2283086875 := by decide +kernel

private theorem valid4 : checkRuns 142 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 142 150,runSpatial i)=4574281128 :=
  @append_run_cost 142 146 4 2291194253 2283086875 (by decide) paid0 word4

private theorem fast8 : fastRuns 150 4=true := by decide +kernel

private theorem checked8 : checkRuns 150 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 150 4=2259573964 := by decide +kernel

private theorem valid8 : checkRuns 142 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 142 154,runSpatial i)=6833855092 :=
  @append_run_cost 142 150 4 4574281128 2259573964 (by decide) paid4 word8

private theorem fast12 : fastRuns 154 4=true := by decide +kernel

private theorem checked12 : checkRuns 154 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 154 4=2247176628 := by decide +kernel

private theorem valid12 : checkRuns 142 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 142 158,runSpatial i)=9081031720 :=
  @append_run_cost 142 154 4 6833855092 2247176628 (by decide) paid8 word12

private theorem fast16 : fastRuns 158 4=true := by decide +kernel

private theorem checked16 : checkRuns 158 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 158 4=2241604692 := by decide +kernel

private theorem valid16 : checkRuns 142 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 142 162,runSpatial i)=11322636412 :=
  @append_run_cost 142 158 4 9081031720 2241604692 (by decide) paid12 word16

private theorem fast20 : fastRuns 162 4=true := by decide +kernel

private theorem checked20 : checkRuns 162 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 162 4=2224456884 := by decide +kernel

private theorem valid20 : checkRuns 142 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 142 166,runSpatial i)=13547093296 :=
  @append_run_cost 142 162 4 11322636412 2224456884 (by decide) paid16 word20

theorem checked_run_part3 : checkRuns 142 24=true := valid20

theorem paid_run_part3 : (∑ i∈Ico 142 166,runSpatial i)=13547093296 := paid20

#print axioms checked_run_part3
#print axioms paid_run_part3

end OppermannP2.D9Terminal.H651
