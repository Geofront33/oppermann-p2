import OppermannP2.Analytic.D9RunTableFast882

namespace OppermannP2.D9Terminal.H882

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 205 4=true := by decide +kernel

private theorem checked0 : checkRuns 205 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 205 4=1887306128 := by decide +kernel

private theorem valid0 : checkRuns 205 4=true := checked0

private theorem paid0 : (∑ i∈Ico 205 209,runSpatial i)=1887306128 :=
  @append_run_cost 205 205 4 0 1887306128 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 209 4=true := by decide +kernel

private theorem checked4 : checkRuns 209 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 209 4=1499804430 := by decide +kernel

private theorem valid4 : checkRuns 205 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 205 213,runSpatial i)=3387110558 :=
  @append_run_cost 205 209 4 1887306128 1499804430 (by decide) paid0 word4

private theorem fast8 : fastRuns 213 4=true := by decide +kernel

private theorem checked8 : checkRuns 213 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 213 4=1549872926 := by decide +kernel

private theorem valid8 : checkRuns 205 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 205 217,runSpatial i)=4936983484 :=
  @append_run_cost 205 213 4 3387110558 1549872926 (by decide) paid4 word8

private theorem fast12 : fastRuns 217 4=true := by decide +kernel

private theorem checked12 : checkRuns 217 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 217 4=1787215693 := by decide +kernel

private theorem valid12 : checkRuns 205 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 205 221,runSpatial i)=6724199177 :=
  @append_run_cost 205 217 4 4936983484 1787215693 (by decide) paid8 word12

private theorem fast16 : fastRuns 221 4=true := by decide +kernel

private theorem checked16 : checkRuns 221 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 221 4=1845350326 := by decide +kernel

private theorem valid16 : checkRuns 205 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 205 225,runSpatial i)=8569549503 :=
  @append_run_cost 205 221 4 6724199177 1845350326 (by decide) paid12 word16

private theorem fast20 : fastRuns 225 4=true := by decide +kernel

private theorem checked20 : checkRuns 225 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 225 4=2354509705 := by decide +kernel

private theorem valid20 : checkRuns 205 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 205 229,runSpatial i)=10924059208 :=
  @append_run_cost 205 225 4 8569549503 2354509705 (by decide) paid16 word20

theorem checked_run_part5 : checkRuns 205 24=true := valid20

theorem paid_run_part5 : (∑ i∈Ico 205 229,runSpatial i)=10924059208 := paid20

#print axioms checked_run_part5
#print axioms paid_run_part5

end OppermannP2.D9Terminal.H882
