import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 331 4=true := by decide +kernel

private theorem checked0 : checkRuns 331 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 331 4=793561386 := by decide +kernel

private theorem valid0 : checkRuns 331 4=true := checked0

private theorem paid0 : (∑ i∈Ico 331 335,runSpatial i)=793561386 :=
  @append_run_cost 331 331 4 0 793561386 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 335 4=true := by decide +kernel

private theorem checked4 : checkRuns 335 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 335 4=746178609 := by decide +kernel

private theorem valid4 : checkRuns 331 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 331 339,runSpatial i)=1539739995 :=
  @append_run_cost 331 335 4 793561386 746178609 (by decide) paid0 word4

private theorem fast8 : fastRuns 339 4=true := by decide +kernel

private theorem checked8 : checkRuns 339 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 339 4=840685861 := by decide +kernel

private theorem valid8 : checkRuns 331 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 331 343,runSpatial i)=2380425856 :=
  @append_run_cost 331 339 4 1539739995 840685861 (by decide) paid4 word8

theorem checked_run_part18 : checkRuns 331 12=true := valid8

theorem paid_run_part18 : (∑ i∈Ico 331 343,runSpatial i)=2380425856 := paid8

#print axioms checked_run_part18
#print axioms paid_run_part18

end OppermannP2.D9Terminal.H1144
