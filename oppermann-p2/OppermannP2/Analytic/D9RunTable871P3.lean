import OppermannP2.Analytic.D9RunTableFast871

namespace OppermannP2.D9Terminal.H871

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 157 4=true := by decide +kernel

private theorem checked0 : checkRuns 157 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 157 4=821235139 := by decide +kernel

private theorem valid0 : checkRuns 157 4=true := checked0

private theorem paid0 : (∑ i∈Ico 157 161,runSpatial i)=821235139 :=
  @append_run_cost 157 157 4 0 821235139 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 161 4=true := by decide +kernel

private theorem checked4 : checkRuns 161 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 161 4=892786588 := by decide +kernel

private theorem valid4 : checkRuns 157 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 157 165,runSpatial i)=1714021727 :=
  @append_run_cost 157 161 4 821235139 892786588 (by decide) paid0 word4

private theorem fast8 : fastRuns 165 4=true := by decide +kernel

private theorem checked8 : checkRuns 165 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 165 4=897500509 := by decide +kernel

private theorem valid8 : checkRuns 157 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 157 169,runSpatial i)=2611522236 :=
  @append_run_cost 157 165 4 1714021727 897500509 (by decide) paid4 word8

private theorem fast12 : fastRuns 169 4=true := by decide +kernel

private theorem checked12 : checkRuns 169 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 169 4=1193819167 := by decide +kernel

private theorem valid12 : checkRuns 157 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 157 173,runSpatial i)=3805341403 :=
  @append_run_cost 157 169 4 2611522236 1193819167 (by decide) paid8 word12

private theorem fast16 : fastRuns 173 4=true := by decide +kernel

private theorem checked16 : checkRuns 173 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 173 4=1341016387 := by decide +kernel

private theorem valid16 : checkRuns 157 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 157 177,runSpatial i)=5146357790 :=
  @append_run_cost 157 173 4 3805341403 1341016387 (by decide) paid12 word16

private theorem fast20 : fastRuns 177 4=true := by decide +kernel

private theorem checked20 : checkRuns 177 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 177 4=872943664 := by decide +kernel

private theorem valid20 : checkRuns 157 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 157 181,runSpatial i)=6019301454 :=
  @append_run_cost 157 177 4 5146357790 872943664 (by decide) paid16 word20

theorem checked_run_part3 : checkRuns 157 24=true := valid20

theorem paid_run_part3 : (∑ i∈Ico 157 181,runSpatial i)=6019301454 := paid20

#print axioms checked_run_part3
#print axioms paid_run_part3

end OppermannP2.D9Terminal.H871
