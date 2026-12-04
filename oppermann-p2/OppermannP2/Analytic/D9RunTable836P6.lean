import OppermannP2.Analytic.D9RunTableFast836

namespace OppermannP2.D9Terminal.H836

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 228 4=true := by decide +kernel

private theorem checked0 : checkRuns 228 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 228 4=775851139 := by decide +kernel

private theorem valid0 : checkRuns 228 4=true := checked0

private theorem paid0 : (∑ i∈Ico 228 232,runSpatial i)=775851139 :=
  @append_run_cost 228 228 4 0 775851139 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 232 4=true := by decide +kernel

private theorem checked4 : checkRuns 232 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 232 4=739352935 := by decide +kernel

private theorem valid4 : checkRuns 228 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 228 236,runSpatial i)=1515204074 :=
  @append_run_cost 228 232 4 775851139 739352935 (by decide) paid0 word4

private theorem fast8 : fastRuns 236 4=true := by decide +kernel

private theorem checked8 : checkRuns 236 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 236 4=705838382 := by decide +kernel

private theorem valid8 : checkRuns 228 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 228 240,runSpatial i)=2221042456 :=
  @append_run_cost 228 236 4 1515204074 705838382 (by decide) paid4 word8

private theorem fast12 : fastRuns 240 4=true := by decide +kernel

private theorem checked12 : checkRuns 240 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 240 4=679276152 := by decide +kernel

private theorem valid12 : checkRuns 228 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 228 244,runSpatial i)=2900318608 :=
  @append_run_cost 228 240 4 2221042456 679276152 (by decide) paid8 word12

private theorem fast16 : fastRuns 244 4=true := by decide +kernel

private theorem checked16 : checkRuns 244 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 244 4=741463977 := by decide +kernel

private theorem valid16 : checkRuns 228 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 228 248,runSpatial i)=3641782585 :=
  @append_run_cost 228 244 4 2900318608 741463977 (by decide) paid12 word16

private theorem fast20 : fastRuns 248 4=true := by decide +kernel

private theorem checked20 : checkRuns 248 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 248 4=713247243 := by decide +kernel

private theorem valid20 : checkRuns 228 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 228 252,runSpatial i)=4355029828 :=
  @append_run_cost 228 248 4 3641782585 713247243 (by decide) paid16 word20

theorem checked_run_part6 : checkRuns 228 24=true := valid20

theorem paid_run_part6 : (∑ i∈Ico 228 252,runSpatial i)=4355029828 := paid20

#print axioms checked_run_part6
#print axioms paid_run_part6

end OppermannP2.D9Terminal.H836
