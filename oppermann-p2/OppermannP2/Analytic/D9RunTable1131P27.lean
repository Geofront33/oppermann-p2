import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 438 4=true := by decide +kernel

private theorem checked0 : checkRuns 438 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 438 4=636631635 := by decide +kernel

private theorem valid0 : checkRuns 438 4=true := checked0

private theorem paid0 : (∑ i∈Ico 438 442,runSpatial i)=636631635 :=
  @append_run_cost 438 438 4 0 636631635 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 442 4=true := by decide +kernel

private theorem checked4 : checkRuns 442 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 442 4=661642111 := by decide +kernel

private theorem valid4 : checkRuns 438 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 438 446,runSpatial i)=1298273746 :=
  @append_run_cost 438 442 4 636631635 661642111 (by decide) paid0 word4

private theorem fast8 : fastRuns 446 4=true := by decide +kernel

private theorem checked8 : checkRuns 446 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 446 4=641158830 := by decide +kernel

private theorem valid8 : checkRuns 438 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 438 450,runSpatial i)=1939432576 :=
  @append_run_cost 438 446 4 1298273746 641158830 (by decide) paid4 word8

theorem checked_run_part27 : checkRuns 438 12=true := valid8

theorem paid_run_part27 : (∑ i∈Ico 438 450,runSpatial i)=1939432576 := paid8

#print axioms checked_run_part27
#print axioms paid_run_part27

end OppermannP2.D9Terminal.H1131
