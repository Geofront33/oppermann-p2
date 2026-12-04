import OppermannP2.Analytic.D9RunTableFast809

namespace OppermannP2.D9Terminal.H809

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 227 4=true := by decide +kernel

private theorem checked0 : checkRuns 227 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 227 4=2366606595 := by decide +kernel

private theorem valid0 : checkRuns 227 4=true := checked0

private theorem paid0 : (∑ i∈Ico 227 231,runSpatial i)=2366606595 :=
  @append_run_cost 227 227 4 0 2366606595 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 231 4=true := by decide +kernel

private theorem checked4 : checkRuns 231 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 231 4=2252139011 := by decide +kernel

private theorem valid4 : checkRuns 227 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 227 235,runSpatial i)=4618745606 :=
  @append_run_cost 227 231 4 2366606595 2252139011 (by decide) paid0 word4

private theorem fast8 : fastRuns 235 4=true := by decide +kernel

private theorem checked8 : checkRuns 235 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 235 4=2465203586 := by decide +kernel

private theorem valid8 : checkRuns 227 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 227 239,runSpatial i)=7083949192 :=
  @append_run_cost 227 235 4 4618745606 2465203586 (by decide) paid4 word8

private theorem fast12 : fastRuns 239 4=true := by decide +kernel

private theorem checked12 : checkRuns 239 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 239 4=2393079647 := by decide +kernel

private theorem valid12 : checkRuns 227 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 227 243,runSpatial i)=9477028839 :=
  @append_run_cost 227 239 4 7083949192 2393079647 (by decide) paid8 word12

private theorem fast16 : fastRuns 243 4=true := by decide +kernel

private theorem checked16 : checkRuns 243 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 243 4=2260319761 := by decide +kernel

private theorem valid16 : checkRuns 227 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 227 247,runSpatial i)=11737348600 :=
  @append_run_cost 227 243 4 9477028839 2260319761 (by decide) paid12 word16

private theorem fast20 : fastRuns 247 4=true := by decide +kernel

private theorem checked20 : checkRuns 247 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 247 4=2183102203 := by decide +kernel

private theorem valid20 : checkRuns 227 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 227 251,runSpatial i)=13920450803 :=
  @append_run_cost 227 247 4 11737348600 2183102203 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 227 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 227 251,runSpatial i)=13920450803 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H809
