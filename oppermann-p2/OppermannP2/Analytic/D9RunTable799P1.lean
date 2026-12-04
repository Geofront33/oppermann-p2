import OppermannP2.Analytic.D9RunTableFast799

namespace OppermannP2.D9Terminal.H799

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 107 4=true := by decide +kernel

private theorem checked0 : checkRuns 107 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 107 4=689637634 := by decide +kernel

private theorem valid0 : checkRuns 107 4=true := checked0

private theorem paid0 : (∑ i∈Ico 107 111,runSpatial i)=689637634 :=
  @append_run_cost 107 107 4 0 689637634 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 111 4=true := by decide +kernel

private theorem checked4 : checkRuns 111 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 111 4=687457490 := by decide +kernel

private theorem valid4 : checkRuns 107 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 107 115,runSpatial i)=1377095124 :=
  @append_run_cost 107 111 4 689637634 687457490 (by decide) paid0 word4

private theorem fast8 : fastRuns 115 4=true := by decide +kernel

private theorem checked8 : checkRuns 115 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 115 4=710744037 := by decide +kernel

private theorem valid8 : checkRuns 107 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 107 119,runSpatial i)=2087839161 :=
  @append_run_cost 107 115 4 1377095124 710744037 (by decide) paid4 word8

private theorem fast12 : fastRuns 119 4=true := by decide +kernel

private theorem checked12 : checkRuns 119 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 119 4=680787277 := by decide +kernel

private theorem valid12 : checkRuns 107 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 107 123,runSpatial i)=2768626438 :=
  @append_run_cost 107 119 4 2087839161 680787277 (by decide) paid8 word12

private theorem fast16 : fastRuns 123 4=true := by decide +kernel

private theorem checked16 : checkRuns 123 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 123 4=777351751 := by decide +kernel

private theorem valid16 : checkRuns 107 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 107 127,runSpatial i)=3545978189 :=
  @append_run_cost 107 123 4 2768626438 777351751 (by decide) paid12 word16

private theorem fast20 : fastRuns 127 4=true := by decide +kernel

private theorem checked20 : checkRuns 127 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 127 4=1022228710 := by decide +kernel

private theorem valid20 : checkRuns 107 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 107 131,runSpatial i)=4568206899 :=
  @append_run_cost 107 127 4 3545978189 1022228710 (by decide) paid16 word20

theorem checked_run_part1 : checkRuns 107 24=true := valid20

theorem paid_run_part1 : (∑ i∈Ico 107 131,runSpatial i)=4568206899 := paid20

#print axioms checked_run_part1
#print axioms paid_run_part1

end OppermannP2.D9Terminal.H799
