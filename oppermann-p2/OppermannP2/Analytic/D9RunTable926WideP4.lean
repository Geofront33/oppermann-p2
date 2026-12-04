import OppermannP2.Analytic.D9RunTableFast926Wide

namespace OppermannP2.D9Terminal.H926Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 189 4=true := by decide +kernel

private theorem checked0 : checkRuns 189 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 189 4=1688802569 := by decide +kernel

private theorem valid0 : checkRuns 189 4=true := checked0

private theorem paid0 : (∑ i∈Ico 189 193,runSpatial i)=1688802569 :=
  @append_run_cost 189 189 4 0 1688802569 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 193 4=true := by decide +kernel

private theorem checked4 : checkRuns 193 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 193 4=1720874356 := by decide +kernel

private theorem valid4 : checkRuns 189 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 189 197,runSpatial i)=3409676925 :=
  @append_run_cost 189 193 4 1688802569 1720874356 (by decide) paid0 word4

private theorem fast8 : fastRuns 197 4=true := by decide +kernel

private theorem checked8 : checkRuns 197 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 197 4=1986636134 := by decide +kernel

private theorem valid8 : checkRuns 189 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 189 201,runSpatial i)=5396313059 :=
  @append_run_cost 189 197 4 3409676925 1986636134 (by decide) paid4 word8

private theorem fast12 : fastRuns 201 4=true := by decide +kernel

private theorem checked12 : checkRuns 201 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 201 4=2037221091 := by decide +kernel

private theorem valid12 : checkRuns 189 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 189 205,runSpatial i)=7433534150 :=
  @append_run_cost 189 201 4 5396313059 2037221091 (by decide) paid8 word12

private theorem fast16 : fastRuns 205 4=true := by decide +kernel

private theorem checked16 : checkRuns 205 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 205 4=2071315617 := by decide +kernel

private theorem valid16 : checkRuns 189 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 189 209,runSpatial i)=9504849767 :=
  @append_run_cost 189 205 4 7433534150 2071315617 (by decide) paid12 word16

private theorem fast20 : fastRuns 209 4=true := by decide +kernel

private theorem checked20 : checkRuns 209 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 209 4=2386039159 := by decide +kernel

private theorem valid20 : checkRuns 189 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 189 213,runSpatial i)=11890888926 :=
  @append_run_cost 189 209 4 9504849767 2386039159 (by decide) paid16 word20

theorem checked_run_part4 : checkRuns 189 24=true := valid20

theorem paid_run_part4 : (∑ i∈Ico 189 213,runSpatial i)=11890888926 := paid20

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H926Wide
