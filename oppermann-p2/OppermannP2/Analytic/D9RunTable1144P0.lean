import OppermannP2.Analytic.D9RunTableFast1144

namespace OppermannP2.D9Terminal.H1144

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 115 4=true := by decide +kernel

private theorem checked0 : checkRuns 115 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 115 4=122967151 := by decide +kernel

private theorem valid0 : checkRuns 115 4=true := checked0

private theorem paid0 : (∑ i∈Ico 115 119,runSpatial i)=122967151 :=
  @append_run_cost 115 115 4 0 122967151 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 119 4=true := by decide +kernel

private theorem checked4 : checkRuns 119 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 119 4=135924409 := by decide +kernel

private theorem valid4 : checkRuns 115 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 115 123,runSpatial i)=258891560 :=
  @append_run_cost 115 119 4 122967151 135924409 (by decide) paid0 word4

private theorem fast8 : fastRuns 123 4=true := by decide +kernel

private theorem checked8 : checkRuns 123 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 123 4=134819972 := by decide +kernel

private theorem valid8 : checkRuns 115 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 115 127,runSpatial i)=393711532 :=
  @append_run_cost 115 123 4 258891560 134819972 (by decide) paid4 word8

theorem checked_run_part0 : checkRuns 115 12=true := valid8

theorem paid_run_part0 : (∑ i∈Ico 115 127,runSpatial i)=393711532 := paid8

#print axioms checked_run_part0
#print axioms paid_run_part0

end OppermannP2.D9Terminal.H1144
