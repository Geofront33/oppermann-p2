import OppermannP2.Analytic.D9RunTableFast770

namespace OppermannP2.D9Terminal.H770

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 227 4=true := by decide +kernel

private theorem checked0 : checkRuns 227 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 227 4=2404170801 := by decide +kernel

private theorem valid0 : checkRuns 227 4=true := checked0

private theorem paid0 : (∑ i∈Ico 227 231,runSpatial i)=2404170801 :=
  @append_run_cost 227 227 4 0 2404170801 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 231 4=true := by decide +kernel

private theorem checked4 : checkRuns 231 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 231 4=2319802961 := by decide +kernel

private theorem valid4 : checkRuns 227 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 227 235,runSpatial i)=4723973762 :=
  @append_run_cost 227 231 4 2404170801 2319802961 (by decide) paid0 word4

private theorem fast8 : fastRuns 235 4=true := by decide +kernel

private theorem checked8 : checkRuns 235 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 235 4=2518943536 := by decide +kernel

private theorem valid8 : checkRuns 227 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 227 239,runSpatial i)=7242917298 :=
  @append_run_cost 227 235 4 4723973762 2518943536 (by decide) paid4 word8

private theorem fast12 : fastRuns 239 4=true := by decide +kernel

private theorem checked12 : checkRuns 239 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 239 4=2433380326 := by decide +kernel

private theorem valid12 : checkRuns 227 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 227 243,runSpatial i)=9676297624 :=
  @append_run_cost 227 239 4 7242917298 2433380326 (by decide) paid8 word12

private theorem fast16 : fastRuns 243 4=true := by decide +kernel

private theorem checked16 : checkRuns 243 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 243 4=2256498892 := by decide +kernel

private theorem valid16 : checkRuns 227 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 227 247,runSpatial i)=11932796516 :=
  @append_run_cost 227 243 4 9676297624 2256498892 (by decide) paid12 word16

private theorem fast20 : fastRuns 247 4=true := by decide +kernel

private theorem checked20 : checkRuns 247 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 247 4=2208956475 := by decide +kernel

private theorem valid20 : checkRuns 227 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 227 251,runSpatial i)=14141752991 :=
  @append_run_cost 227 247 4 11932796516 2208956475 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 227 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 227 251,runSpatial i)=14141752991 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H770
