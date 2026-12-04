import OppermannP2.Analytic.D9RunTableFast1067Wide

namespace OppermannP2.D9Terminal.H1067Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 453 4=true := by decide +kernel

private theorem checked0 : checkRuns 453 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 453 4=1292317299 := by decide +kernel

private theorem valid0 : checkRuns 453 4=true := checked0

private theorem paid0 : (∑ i∈Ico 453 457,runSpatial i)=1292317299 :=
  @append_run_cost 453 453 4 0 1292317299 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 457 4=true := by decide +kernel

private theorem checked4 : checkRuns 457 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 457 4=1172114215 := by decide +kernel

private theorem valid4 : checkRuns 453 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 453 461,runSpatial i)=2464431514 :=
  @append_run_cost 453 457 4 1292317299 1172114215 (by decide) paid0 word4

private theorem fast8 : fastRuns 461 4=true := by decide +kernel

private theorem checked8 : checkRuns 461 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 461 4=1484439796 := by decide +kernel

private theorem valid8 : checkRuns 453 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 453 465,runSpatial i)=3948871310 :=
  @append_run_cost 453 461 4 2464431514 1484439796 (by decide) paid4 word8

private theorem fast12 : fastRuns 465 4=true := by decide +kernel

private theorem checked12 : checkRuns 465 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 465 4=2063130744 := by decide +kernel

private theorem valid12 : checkRuns 453 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 453 469,runSpatial i)=6012002054 :=
  @append_run_cost 453 465 4 3948871310 2063130744 (by decide) paid8 word12

private theorem fast16 : fastRuns 469 4=true := by decide +kernel

private theorem checked16 : checkRuns 469 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 469 4=1745533216 := by decide +kernel

private theorem valid16 : checkRuns 453 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 453 473,runSpatial i)=7757535270 :=
  @append_run_cost 453 469 4 6012002054 1745533216 (by decide) paid12 word16

private theorem fast20 : fastRuns 473 4=true := by decide +kernel

private theorem checked20 : checkRuns 473 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 473 4=1593477208 := by decide +kernel

private theorem valid20 : checkRuns 453 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 453 477,runSpatial i)=9351012478 :=
  @append_run_cost 453 473 4 7757535270 1593477208 (by decide) paid16 word20

theorem checked_run_part15 : checkRuns 453 24=true := valid20

theorem paid_run_part15 : (∑ i∈Ico 453 477,runSpatial i)=9351012478 := paid20

#print axioms checked_run_part15
#print axioms paid_run_part15

end OppermannP2.D9Terminal.H1067Wide
