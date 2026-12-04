import OppermannP2.Analytic.D9RunTableFast680

namespace OppermannP2.D9Terminal.H680

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 166 4=true := by decide +kernel

private theorem checked0 : checkRuns 166 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 166 4=2742215888 := by decide +kernel

private theorem valid0 : checkRuns 166 4=true := checked0

private theorem paid0 : (∑ i∈Ico 166 170,runSpatial i)=2742215888 :=
  @append_run_cost 166 166 4 0 2742215888 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 170 4=true := by decide +kernel

private theorem checked4 : checkRuns 170 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 170 4=3056706963 := by decide +kernel

private theorem valid4 : checkRuns 166 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 166 174,runSpatial i)=5798922851 :=
  @append_run_cost 166 170 4 2742215888 3056706963 (by decide) paid0 word4

private theorem fast8 : fastRuns 174 4=true := by decide +kernel

private theorem checked8 : checkRuns 174 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 174 4=3052185606 := by decide +kernel

private theorem valid8 : checkRuns 166 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 166 178,runSpatial i)=8851108457 :=
  @append_run_cost 166 174 4 5798922851 3052185606 (by decide) paid4 word8

private theorem fast12 : fastRuns 178 4=true := by decide +kernel

private theorem checked12 : checkRuns 178 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 178 4=2844187436 := by decide +kernel

private theorem valid12 : checkRuns 166 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 166 182,runSpatial i)=11695295893 :=
  @append_run_cost 166 178 4 8851108457 2844187436 (by decide) paid8 word12

private theorem fast16 : fastRuns 182 4=true := by decide +kernel

private theorem checked16 : checkRuns 182 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 182 4=2648534238 := by decide +kernel

private theorem valid16 : checkRuns 166 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 166 186,runSpatial i)=14343830131 :=
  @append_run_cost 166 182 4 11695295893 2648534238 (by decide) paid12 word16

private theorem fast20 : fastRuns 186 4=true := by decide +kernel

private theorem checked20 : checkRuns 186 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 186 4=2256204890 := by decide +kernel

private theorem valid20 : checkRuns 166 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 166 190,runSpatial i)=16600035021 :=
  @append_run_cost 166 186 4 14343830131 2256204890 (by decide) paid16 word20

theorem checked_run_part4 : checkRuns 166 24=true := valid20

theorem paid_run_part4 : (∑ i∈Ico 166 190,runSpatial i)=16600035021 := paid20

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H680
