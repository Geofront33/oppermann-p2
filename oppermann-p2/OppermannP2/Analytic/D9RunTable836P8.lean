import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 276 4=true := by decide +kernel

private theorem checked0 : checkRuns 276 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 276 4=674620498 := by decide +kernel

private theorem valid0 : checkRuns 276 4=true := checked0

private theorem paid0 : (∑ i∈Ico 276 280,runSpatial i)=674620498 :=
  @append_run_cost 276 276 4 0 674620498 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 280 4=true := by decide +kernel

private theorem checked4 : checkRuns 280 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 280 4=648500174 := by decide +kernel

private theorem valid4 : checkRuns 276 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 276 284,runSpatial i)=1323120672 :=
  @append_run_cost 276 280 4 674620498 648500174 (by decide) paid0 word4

private theorem fast8 : fastRuns 284 4=true := by decide +kernel

private theorem checked8 : checkRuns 284 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 284 4=610622607 := by decide +kernel

private theorem valid8 : checkRuns 276 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 276 288,runSpatial i)=1933743279 :=
  @append_run_cost 276 284 4 1323120672 610622607 (by decide) paid4 word8

private theorem fast12 : fastRuns 288 4=true := by decide +kernel

private theorem checked12 : checkRuns 288 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 288 4=674234981 := by decide +kernel

private theorem valid12 : checkRuns 276 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 276 292,runSpatial i)=2607978260 :=
  @append_run_cost 276 288 4 1933743279 674234981 (by decide) paid8 word12

private theorem fast16 : fastRuns 292 4=true := by decide +kernel

private theorem checked16 : checkRuns 292 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 292 4=635676508 := by decide +kernel

private theorem valid16 : checkRuns 276 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 276 296,runSpatial i)=3243654768 :=
  @append_run_cost 276 292 4 2607978260 635676508 (by decide) paid12 word16

private theorem fast20 : fastRuns 296 4=true := by decide +kernel

private theorem checked20 : checkRuns 296 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 296 4=695294168 := by decide +kernel

private theorem valid20 : checkRuns 276 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 276 300,runSpatial i)=3938948936 :=
  @append_run_cost 276 296 4 3243654768 695294168 (by decide) paid16 word20

theorem checked_run_part8 : checkRuns 276 24=true := valid20

theorem paid_run_part8 : (∑ i∈Ico 276 300,runSpatial i)=3938948936 := paid20

#print axioms checked_run_part8
#print axioms paid_run_part8

end OppermannP2.D9Terminal.H836
