import OppermannP2.Analytic.D9RunTableFast1131

namespace OppermannP2.D9Terminal.H1131

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 258 4=true := by decide +kernel

private theorem checked0 : checkRuns 258 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 258 4=877553851 := by decide +kernel

private theorem valid0 : checkRuns 258 4=true := checked0

private theorem paid0 : (∑ i∈Ico 258 262,runSpatial i)=877553851 :=
  @append_run_cost 258 258 4 0 877553851 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 262 4=true := by decide +kernel

private theorem checked4 : checkRuns 262 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 262 4=893249508 := by decide +kernel

private theorem valid4 : checkRuns 258 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 258 266,runSpatial i)=1770803359 :=
  @append_run_cost 258 262 4 877553851 893249508 (by decide) paid0 word4

private theorem fast8 : fastRuns 266 4=true := by decide +kernel

private theorem checked8 : checkRuns 266 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 266 4=917644993 := by decide +kernel

private theorem valid8 : checkRuns 258 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 258 270,runSpatial i)=2688448352 :=
  @append_run_cost 258 266 4 1770803359 917644993 (by decide) paid4 word8

theorem checked_run_part12 : checkRuns 258 12=true := valid8

theorem paid_run_part12 : (∑ i∈Ico 258 270,runSpatial i)=2688448352 := paid8

#print axioms checked_run_part12
#print axioms paid_run_part12

end OppermannP2.D9Terminal.H1131
