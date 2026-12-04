import OppermannP2.Analytic.D9RunTableFast871

namespace OppermannP2.D9Terminal.H871

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 301 4=true := by decide +kernel

private theorem checked0 : checkRuns 301 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 301 4=1239295847 := by decide +kernel

private theorem valid0 : checkRuns 301 4=true := checked0

private theorem paid0 : (∑ i∈Ico 301 305,runSpatial i)=1239295847 :=
  @append_run_cost 301 301 4 0 1239295847 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 305 4=true := by decide +kernel

private theorem checked4 : checkRuns 305 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 305 4=1349818704 := by decide +kernel

private theorem valid4 : checkRuns 301 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 301 309,runSpatial i)=2589114551 :=
  @append_run_cost 301 305 4 1239295847 1349818704 (by decide) paid0 word4

private theorem fast8 : fastRuns 309 4=true := by decide +kernel

private theorem checked8 : checkRuns 309 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 309 4=1704690298 := by decide +kernel

private theorem valid8 : checkRuns 301 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 301 313,runSpatial i)=4293804849 :=
  @append_run_cost 301 309 4 2589114551 1704690298 (by decide) paid4 word8

private theorem fast12 : fastRuns 313 4=true := by decide +kernel

private theorem checked12 : checkRuns 313 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 313 4=1880010992 := by decide +kernel

private theorem valid12 : checkRuns 301 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 301 317,runSpatial i)=6173815841 :=
  @append_run_cost 301 313 4 4293804849 1880010992 (by decide) paid8 word12

private theorem fast16 : fastRuns 317 4=true := by decide +kernel

private theorem checked16 : checkRuns 317 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 317 4=2337610969 := by decide +kernel

private theorem valid16 : checkRuns 301 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 301 321,runSpatial i)=8511426810 :=
  @append_run_cost 301 317 4 6173815841 2337610969 (by decide) paid12 word16

private theorem fast20 : fastRuns 321 4=true := by decide +kernel

private theorem checked20 : checkRuns 321 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 321 4=2263467690 := by decide +kernel

private theorem valid20 : checkRuns 301 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 301 325,runSpatial i)=10774894500 :=
  @append_run_cost 301 321 4 8511426810 2263467690 (by decide) paid16 word20

theorem checked_run_part9 : checkRuns 301 24=true := valid20

theorem paid_run_part9 : (∑ i∈Ico 301 325,runSpatial i)=10774894500 := paid20

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H871
