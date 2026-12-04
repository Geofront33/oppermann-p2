import OppermannP2.Analytic.D9RunTableFast680

namespace OppermannP2.D9Terminal.H680

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 190 4=true := by decide +kernel

private theorem checked0 : checkRuns 190 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 190 4=2122508428 := by decide +kernel

private theorem valid0 : checkRuns 190 4=true := checked0

private theorem paid0 : (∑ i∈Ico 190 194,runSpatial i)=2122508428 :=
  @append_run_cost 190 190 4 0 2122508428 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 194 4=true := by decide +kernel

private theorem checked4 : checkRuns 194 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 194 4=2354050253 := by decide +kernel

private theorem valid4 : checkRuns 190 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 190 198,runSpatial i)=4476558681 :=
  @append_run_cost 190 194 4 2122508428 2354050253 (by decide) paid0 word4

private theorem fast8 : fastRuns 198 4=true := by decide +kernel

private theorem checked8 : checkRuns 198 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 198 4=2212601565 := by decide +kernel

private theorem valid8 : checkRuns 190 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 190 202,runSpatial i)=6689160246 :=
  @append_run_cost 190 198 4 4476558681 2212601565 (by decide) paid4 word8

private theorem fast12 : fastRuns 202 4=true := by decide +kernel

private theorem checked12 : checkRuns 202 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 202 4=2149430256 := by decide +kernel

private theorem valid12 : checkRuns 190 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 190 206,runSpatial i)=8838590502 :=
  @append_run_cost 190 202 4 6689160246 2149430256 (by decide) paid8 word12

private theorem fast16 : fastRuns 206 4=true := by decide +kernel

private theorem checked16 : checkRuns 206 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 206 4=2313630158 := by decide +kernel

private theorem valid16 : checkRuns 190 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 190 210,runSpatial i)=11152220660 :=
  @append_run_cost 190 206 4 8838590502 2313630158 (by decide) paid12 word16

private theorem fast20 : fastRuns 210 4=true := by decide +kernel

private theorem checked20 : checkRuns 210 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 210 4=2229281414 := by decide +kernel

private theorem valid20 : checkRuns 190 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 190 214,runSpatial i)=13381502074 :=
  @append_run_cost 190 210 4 11152220660 2229281414 (by decide) paid16 word20

theorem checked_run_part5 : checkRuns 190 24=true := valid20

theorem paid_run_part5 : (∑ i∈Ico 190 214,runSpatial i)=13381502074 := paid20

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H680
