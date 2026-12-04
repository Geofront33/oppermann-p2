import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 523 4=true := by decide +kernel

private theorem checked0 : checkRuns 523 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 523 4=2121556323 := by decide +kernel

private theorem valid0 : checkRuns 523 4=true := checked0

private theorem paid0 : (∑ i∈Ico 523 527,runSpatial i)=2121556323 :=
  @append_run_cost 523 523 4 0 2121556323 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 527 4=true := by decide +kernel

private theorem checked4 : checkRuns 527 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 527 4=2310305335 := by decide +kernel

private theorem valid4 : checkRuns 523 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 523 531,runSpatial i)=4431861658 :=
  @append_run_cost 523 527 4 2121556323 2310305335 (by decide) paid0 word4

private theorem fast8 : fastRuns 531 4=true := by decide +kernel

private theorem checked8 : checkRuns 531 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 531 4=2942116120 := by decide +kernel

private theorem valid8 : checkRuns 523 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 523 535,runSpatial i)=7373977778 :=
  @append_run_cost 523 531 4 4431861658 2942116120 (by decide) paid4 word8

theorem checked_run_part34 : checkRuns 523 12=true := valid8

theorem paid_run_part34 : (∑ i∈Ico 523 535,runSpatial i)=7373977778 := paid8

#print axioms checked_run_part34
#print axioms paid_run_part34

end OppermannP2.D9Terminal.H1144
