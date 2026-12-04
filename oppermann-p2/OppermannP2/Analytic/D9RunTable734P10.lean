import OppermannP2.Analytic.D9RunTableFast734

namespace OppermannP2.D9Terminal.H734

open Finset

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem fast0 : fastRuns 310 4=true := by decide +kernel

private theorem checked0 : checkRuns 310 4=true := checkRuns_of_fast fast0

private theorem word0 : runSpatialGroup 310 4=3072199809 := by decide +kernel

private theorem valid0 : checkRuns 310 4=true := checked0

private theorem paid0 : (∑ i∈Ico 310 314,runSpatial i)=3072199809 :=
  @append_run_cost 310 310 4 0 3072199809 (by decide) (by simp only [Ico_self,sum_empty]) word0

private theorem fast4 : fastRuns 314 4=true := by decide +kernel

private theorem checked4 : checkRuns 314 4=true := checkRuns_of_fast fast4

private theorem word4 : runSpatialGroup 314 4=3867662809 := by decide +kernel

private theorem valid4 : checkRuns 310 8=true := join_run_checks valid0 checked4

private theorem paid4 : (∑ i∈Ico 310 318,runSpatial i)=6939862618 :=
  @append_run_cost 310 314 4 3072199809 3867662809 (by decide) paid0 word4

private theorem fast8 : fastRuns 318 4=true := by decide +kernel

private theorem checked8 : checkRuns 318 4=true := checkRuns_of_fast fast8

private theorem word8 : runSpatialGroup 318 4=3829573237 := by decide +kernel

private theorem valid8 : checkRuns 310 12=true := join_run_checks valid4 checked8

private theorem paid8 : (∑ i∈Ico 310 322,runSpatial i)=10769435855 :=
  @append_run_cost 310 318 4 6939862618 3829573237 (by decide) paid4 word8

private theorem fast12 : fastRuns 322 4=true := by decide +kernel

private theorem checked12 : checkRuns 322 4=true := checkRuns_of_fast fast12

private theorem word12 : runSpatialGroup 322 4=3836169326 := by decide +kernel

private theorem valid12 : checkRuns 310 16=true := join_run_checks valid8 checked12

private theorem paid12 : (∑ i∈Ico 310 326,runSpatial i)=14605605181 :=
  @append_run_cost 310 322 4 10769435855 3836169326 (by decide) paid8 word12

private theorem fast16 : fastRuns 326 4=true := by decide +kernel

private theorem checked16 : checkRuns 326 4=true := checkRuns_of_fast fast16

private theorem word16 : runSpatialGroup 326 4=5336003677 := by decide +kernel

private theorem valid16 : checkRuns 310 20=true := join_run_checks valid12 checked16

private theorem paid16 : (∑ i∈Ico 310 330,runSpatial i)=19941608858 :=
  @append_run_cost 310 326 4 14605605181 5336003677 (by decide) paid12 word16

private theorem fast20 : fastRuns 330 4=true := by decide +kernel

private theorem checked20 : checkRuns 330 4=true := checkRuns_of_fast fast20

private theorem word20 : runSpatialGroup 330 4=5391264086 := by decide +kernel

private theorem valid20 : checkRuns 310 24=true := join_run_checks valid16 checked20

private theorem paid20 : (∑ i∈Ico 310 334,runSpatial i)=25332872944 :=
  @append_run_cost 310 330 4 19941608858 5391264086 (by decide) paid16 word20

theorem checked_run_part10 : checkRuns 310 24=true := valid20

theorem paid_run_part10 : (∑ i∈Ico 310 334,runSpatial i)=25332872944 := paid20

#print axioms checked_run_part10
#print axioms paid_run_part10

end OppermannP2.D9Terminal.H734
