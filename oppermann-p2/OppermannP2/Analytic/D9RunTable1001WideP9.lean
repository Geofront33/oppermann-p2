import OppermannP2.Analytic.D9RunTableFast1001Wide

namespace OppermannP2.D9Terminal.H1001Wide

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 309 4=true := by decide +kernel

private theorem checked0 : checkRuns 309 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 309 4=1860809982 := by decide +kernel

private theorem valid0 : checkRuns 309 4=true := checked0

private theorem paid0 : (∑ i∈Ico 309 313,runSpatial i)=1860809982 :=
  @append_run_cost 309 309 4 0 1860809982 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 313 4=true := by decide +kernel

private theorem checked4 : checkRuns 313 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 313 4=1791001223 := by decide +kernel

private theorem valid4 : checkRuns 309 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 309 317,runSpatial i)=3651811205 :=
  @append_run_cost 309 313 4 1860809982 1791001223 (by decide) paid0 word4

private theorem fast8 : fastRuns 317 4=true := by decide +kernel

private theorem checked8 : checkRuns 317 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 317 4=1471944185 := by decide +kernel

private theorem valid8 : checkRuns 309 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 309 321,runSpatial i)=5123755390 :=
  @append_run_cost 309 317 4 3651811205 1471944185 (by decide) paid4 word8

private theorem fast12 : fastRuns 321 4=true := by decide +kernel

private theorem checked12 : checkRuns 321 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 321 4=1101674405 := by decide +kernel

private theorem valid12 : checkRuns 309 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 309 325,runSpatial i)=6225429795 :=
  @append_run_cost 309 321 4 5123755390 1101674405 (by decide) paid8 word12

private theorem fast16 : fastRuns 325 4=true := by decide +kernel

private theorem checked16 : checkRuns 325 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 325 4=1187537144 := by decide +kernel

private theorem valid16 : checkRuns 309 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 309 329,runSpatial i)=7412966939 :=
  @append_run_cost 309 325 4 6225429795 1187537144 (by decide) paid12 word16

private theorem fast20 : fastRuns 329 4=true := by decide +kernel

private theorem checked20 : checkRuns 329 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 329 4=1298591861 := by decide +kernel

private theorem valid20 : checkRuns 309 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 309 333,runSpatial i)=8711558800 :=
  @append_run_cost 309 329 4 7412966939 1298591861 (by decide) paid16 word20

theorem checked_run_part9 : checkRuns 309 24=true := valid20

theorem paid_run_part9 : (∑ i∈Ico 309 333,runSpatial i)=8711558800 := paid20

#print axioms checked_run_part9
#print axioms paid_run_part9

end OppermannP2.D9Terminal.H1001Wide
