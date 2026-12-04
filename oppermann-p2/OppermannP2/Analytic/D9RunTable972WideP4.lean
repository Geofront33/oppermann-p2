import OppermannP2.Analytic.D9RunTableFast972Wide

namespace OppermannP2.D9Terminal.H972Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 189 4=true := by decide +kernel

private theorem checked0 : checkRuns 189 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 189 4=1203009009 := by decide +kernel

private theorem valid0 : checkRuns 189 4=true := checked0

private theorem paid0 : (∑ i∈Ico 189 193,runSpatial i)=1203009009 :=
  @append_run_cost 189 189 4 0 1203009009 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 193 4=true := by decide +kernel

private theorem checked4 : checkRuns 193 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 193 4=1230958370 := by decide +kernel

private theorem valid4 : checkRuns 189 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 189 197,runSpatial i)=2433967379 :=
  @append_run_cost 189 193 4 1203009009 1230958370 (by decide) paid0 word4

private theorem fast8 : fastRuns 197 4=true := by decide +kernel

private theorem checked8 : checkRuns 197 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 197 4=1398773124 := by decide +kernel

private theorem valid8 : checkRuns 189 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 189 201,runSpatial i)=3832740503 :=
  @append_run_cost 189 197 4 2433967379 1398773124 (by decide) paid4 word8

private theorem fast12 : fastRuns 201 4=true := by decide +kernel

private theorem checked12 : checkRuns 201 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 201 4=1198693756 := by decide +kernel

private theorem valid12 : checkRuns 189 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 189 205,runSpatial i)=5031434259 :=
  @append_run_cost 189 201 4 3832740503 1198693756 (by decide) paid8 word12

private theorem fast16 : fastRuns 205 4=true := by decide +kernel

private theorem checked16 : checkRuns 205 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 205 4=1212948223 := by decide +kernel

private theorem valid16 : checkRuns 189 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 189 209,runSpatial i)=6244382482 :=
  @append_run_cost 189 205 4 5031434259 1212948223 (by decide) paid12 word16

private theorem fast20 : fastRuns 209 4=true := by decide +kernel

private theorem checked20 : checkRuns 209 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 209 4=1563701675 := by decide +kernel

private theorem valid20 : checkRuns 189 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 189 213,runSpatial i)=7808084157 :=
  @append_run_cost 189 209 4 6244382482 1563701675 (by decide) paid16 word20

theorem checked_run_part4 : checkRuns 189 24=true := valid20

theorem paid_run_part4 : (∑ i∈Ico 189 213,runSpatial i)=7808084157 := paid20

#print axioms checked_run_part4
#print axioms paid_run_part4

end OppermannP2.D9Terminal.H972Wide
