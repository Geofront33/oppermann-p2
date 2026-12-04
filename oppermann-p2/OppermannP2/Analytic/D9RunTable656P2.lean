import OppermannP2.Analytic.D9RunTableFast656

namespace OppermannP2.D9Terminal.H656

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 118 4=true := by decide +kernel

private theorem checked0 : checkRuns 118 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 118 4=1547853458 := by decide +kernel

private theorem valid0 : checkRuns 118 4=true := checked0

private theorem paid0 : (∑ i∈Ico 118 122,runSpatial i)=1547853458 :=
  @append_run_cost 118 118 4 0 1547853458 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 122 4=true := by decide +kernel

private theorem checked4 : checkRuns 122 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 122 4=1592269857 := by decide +kernel

private theorem valid4 : checkRuns 118 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 118 126,runSpatial i)=3140123315 :=
  @append_run_cost 118 122 4 1547853458 1592269857 (by decide) paid0 word4

private theorem fast8 : fastRuns 126 4=true := by decide +kernel

private theorem checked8 : checkRuns 126 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 126 4=1850596735 := by decide +kernel

private theorem valid8 : checkRuns 118 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 118 130,runSpatial i)=4990720050 :=
  @append_run_cost 118 126 4 3140123315 1850596735 (by decide) paid4 word8

private theorem fast12 : fastRuns 130 4=true := by decide +kernel

private theorem checked12 : checkRuns 130 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 130 4=1916461761 := by decide +kernel

private theorem valid12 : checkRuns 118 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 118 134,runSpatial i)=6907181811 :=
  @append_run_cost 118 130 4 4990720050 1916461761 (by decide) paid8 word12

private theorem fast16 : fastRuns 134 4=true := by decide +kernel

private theorem checked16 : checkRuns 134 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 134 4=2207474718 := by decide +kernel

private theorem valid16 : checkRuns 118 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 118 138,runSpatial i)=9114656529 :=
  @append_run_cost 118 134 4 6907181811 2207474718 (by decide) paid12 word16

private theorem fast20 : fastRuns 138 4=true := by decide +kernel

private theorem checked20 : checkRuns 138 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 138 4=2293009795 := by decide +kernel

private theorem valid20 : checkRuns 118 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 118 142,runSpatial i)=11407666324 :=
  @append_run_cost 118 138 4 9114656529 2293009795 (by decide) paid16 word20

theorem checked_run_part2 : checkRuns 118 24=true := valid20

theorem paid_run_part2 : (∑ i∈Ico 118 142,runSpatial i)=11407666324 := paid20

#print axioms checked_run_part2
#print axioms paid_run_part2

end OppermannP2.D9Terminal.H656
