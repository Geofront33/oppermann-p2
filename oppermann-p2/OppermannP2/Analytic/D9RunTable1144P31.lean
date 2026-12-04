import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 487 4=true := by decide +kernel

private theorem checked0 : checkRuns 487 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 487 4=1181775405 := by decide +kernel

private theorem valid0 : checkRuns 487 4=true := checked0

private theorem paid0 : (∑ i∈Ico 487 491,runSpatial i)=1181775405 :=
  @append_run_cost 487 487 4 0 1181775405 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 491 4=true := by decide +kernel

private theorem checked4 : checkRuns 491 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 491 4=1166947307 := by decide +kernel

private theorem valid4 : checkRuns 487 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 487 495,runSpatial i)=2348722712 :=
  @append_run_cost 487 491 4 1181775405 1166947307 (by decide) paid0 word4

private theorem fast8 : fastRuns 495 4=true := by decide +kernel

private theorem checked8 : checkRuns 495 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 495 4=1156126228 := by decide +kernel

private theorem valid8 : checkRuns 487 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 487 499,runSpatial i)=3504848940 :=
  @append_run_cost 487 495 4 2348722712 1156126228 (by decide) paid4 word8

theorem checked_run_part31 : checkRuns 487 12=true := valid8

theorem paid_run_part31 : (∑ i∈Ico 487 499,runSpatial i)=3504848940 := paid8

#print axioms checked_run_part31
#print axioms paid_run_part31

end OppermannP2.D9Terminal.H1144
