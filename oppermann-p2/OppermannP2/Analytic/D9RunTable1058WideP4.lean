import OppermannP2.Analytic.D9RunTableFast1058Wide

namespace OppermannP2.D9Terminal.H1058Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 189 4=true := by decide +kernel

private theorem checked0 : checkRuns 189 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 189 4=205061388 := by decide +kernel

private theorem valid0 : checkRuns 189 4=true := checked0

private theorem paid0 : (∑ i∈Ico 189 193,runSpatial i)=205061388 :=
  @append_run_cost 189 189 4 0 205061388 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 193 4=true := by decide +kernel

private theorem checked4 : checkRuns 193 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 193 4=193100637 := by decide +kernel

private theorem valid4 : checkRuns 189 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 189 197,runSpatial i)=398162025 :=
  @append_run_cost 189 193 4 205061388 193100637 (by decide) paid0 word4

private theorem fast8 : fastRuns 197 4=true := by decide +kernel

private theorem checked8 : checkRuns 197 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 197 4=215864952 := by decide +kernel

private theorem valid8 : checkRuns 189 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 189 201,runSpatial i)=614026977 :=
  @append_run_cost 189 197 4 398162025 215864952 (by decide) paid4 word8

private theorem fast12 : fastRuns 201 4=true := by decide +kernel

private theorem checked12 : checkRuns 201 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 201 4=285918062 := by decide +kernel

private theorem valid12 : checkRuns 189 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 189 205,runSpatial i)=899945039 :=
  @append_run_cost 189 201 4 614026977 285918062 (by decide) paid8 word12

private theorem fast16 : fastRuns 205 4=true := by decide +kernel

private theorem checked16 : checkRuns 205 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 205 4=222607395 := by decide +kernel

private theorem valid16 : checkRuns 189 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 189 209,runSpatial i)=1122552434 :=
  @append_run_cost 189 205 4 899945039 222607395 (by decide) paid12 word16

private theorem fast20 : fastRuns 209 4=true := by decide +kernel

private theorem checked20 : checkRuns 209 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 209 4=292431184 := by decide +kernel

private theorem valid20 : checkRuns 189 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 189 213,runSpatial i)=1414983618 :=
  @append_run_cost 189 209 4 1122552434 292431184 (by decide) paid16 word20

theorem checked_run_part4 : checkRuns 189 24=true := valid20

theorem paid_run_part4 : (∑ i∈Ico 189 213,runSpatial i)=1414983618 := paid20

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H1058Wide
