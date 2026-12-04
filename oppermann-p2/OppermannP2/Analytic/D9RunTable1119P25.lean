import OppermannP2.Analytic.D9RunTableFast1119

namespace OppermannP2.D9Terminal.H1119

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 413 4=true := by decide +kernel

private theorem checked0 : checkRuns 413 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 413 4=689424346 := by decide +kernel

private theorem valid0 : checkRuns 413 4=true := checked0

private theorem paid0 : (∑ i∈Ico 413 417,runSpatial i)=689424346 :=
  @append_run_cost 413 413 4 0 689424346 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 417 4=true := by decide +kernel

private theorem checked4 : checkRuns 417 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 417 4=640358044 := by decide +kernel

private theorem valid4 : checkRuns 413 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 413 421,runSpatial i)=1329782390 :=
  @append_run_cost 413 417 4 689424346 640358044 (by decide) paid0 word4

private theorem fast8 : fastRuns 421 4=true := by decide +kernel

private theorem checked8 : checkRuns 421 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 421 4=721675200 := by decide +kernel

private theorem valid8 : checkRuns 413 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 413 425,runSpatial i)=2051457590 :=
  @append_run_cost 413 421 4 1329782390 721675200 (by decide) paid4 word8

theorem checked_run_part25 : checkRuns 413 12=true := valid8

theorem paid_run_part25 : (∑ i∈Ico 413 425,runSpatial i)=2051457590 := paid8

#print axioms checked_run_part25
#print axioms paid_run_part25

end OppermannP2.D9Terminal.H1119
