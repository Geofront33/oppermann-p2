import OppermannP2.Analytic.D9RunTableFast824

namespace OppermannP2.D9Terminal.H824

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 227 4=true := by decide +kernel

private theorem checked0 : checkRuns 227 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 227 4=1763093960 := by decide +kernel

private theorem valid0 : checkRuns 227 4=true := checked0

private theorem paid0 : (∑ i∈Ico 227 231,runSpatial i)=1763093960 :=
  @append_run_cost 227 227 4 0 1763093960 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 231 4=true := by decide +kernel

private theorem checked4 : checkRuns 231 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 231 4=1666554327 := by decide +kernel

private theorem valid4 : checkRuns 227 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 227 235,runSpatial i)=3429648287 :=
  @append_run_cost 227 231 4 1763093960 1666554327 (by decide) paid0 word4

private theorem fast8 : fastRuns 235 4=true := by decide +kernel

private theorem checked8 : checkRuns 235 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 235 4=1833830151 := by decide +kernel

private theorem valid8 : checkRuns 227 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 227 239,runSpatial i)=5263478438 :=
  @append_run_cost 227 235 4 3429648287 1833830151 (by decide) paid4 word8

private theorem fast12 : fastRuns 239 4=true := by decide +kernel

private theorem checked12 : checkRuns 239 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 239 4=1541036189 := by decide +kernel

private theorem valid12 : checkRuns 227 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 227 243,runSpatial i)=6804514627 :=
  @append_run_cost 227 239 4 5263478438 1541036189 (by decide) paid8 word12

private theorem fast16 : fastRuns 243 4=true := by decide +kernel

private theorem checked16 : checkRuns 243 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 243 4=1676482538 := by decide +kernel

private theorem valid16 : checkRuns 227 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 227 247,runSpatial i)=8480997165 :=
  @append_run_cost 227 243 4 6804514627 1676482538 (by decide) paid12 word16

private theorem fast20 : fastRuns 247 4=true := by decide +kernel

private theorem checked20 : checkRuns 247 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 247 4=1619479278 := by decide +kernel

private theorem valid20 : checkRuns 227 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 227 251,runSpatial i)=10100476443 :=
  @append_run_cost 227 247 4 8480997165 1619479278 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 227 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 227 251,runSpatial i)=10100476443 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H824
