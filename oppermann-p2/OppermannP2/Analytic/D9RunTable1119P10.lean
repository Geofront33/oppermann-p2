import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 233 4=true := by decide +kernel

private theorem checked0 : checkRuns 233 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 233 4=635193939 := by decide +kernel

private theorem valid0 : checkRuns 233 4=true := checked0

private theorem paid0 : (∑ i∈Ico 233 237,runSpatial i)=635193939 :=
  @append_run_cost 233 233 4 0 635193939 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 237 4=true := by decide +kernel

private theorem checked4 : checkRuns 237 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 237 4=649355063 := by decide +kernel

private theorem valid4 : checkRuns 233 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 233 241,runSpatial i)=1284549002 :=
  @append_run_cost 233 237 4 635193939 649355063 (by decide) paid0 word4

private theorem fast8 : fastRuns 241 4=true := by decide +kernel

private theorem checked8 : checkRuns 241 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 241 4=738620303 := by decide +kernel

private theorem valid8 : checkRuns 233 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 233 245,runSpatial i)=2023169305 :=
  @append_run_cost 233 241 4 1284549002 738620303 (by decide) paid4 word8

theorem checked_run_part10 : checkRuns 233 12=true := valid8

theorem paid_run_part10 : (∑ i∈Ico 233 245,runSpatial i)=2023169305 := paid8

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H1119
