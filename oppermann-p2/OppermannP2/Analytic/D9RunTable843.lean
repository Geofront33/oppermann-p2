import OppermannP2.Analytic.D9RunTable843P0

import OppermannP2.Analytic.D9RunTable843P1

import OppermannP2.Analytic.D9RunTable843P2

import OppermannP2.Analytic.D9RunTable843P3

import OppermannP2.Analytic.D9RunTable843P4

import OppermannP2.Analytic.D9RunTable843P5

import OppermannP2.Analytic.D9RunTable843P6

import OppermannP2.Analytic.D9RunTable843P7

import OppermannP2.Analytic.D9RunTable843P8

import OppermannP2.Analytic.D9RunTable843P9

import OppermannP2.Analytic.D9RunTable843P10

import OppermannP2.Analytic.D9RunTable843P11

import OppermannP2.Analytic.D9RunTable843P12

namespace OppermannP2.D9Terminal.H843

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 85 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 85 109,runSpatial i)=943869539 := paid_run_part0

private theorem checkedThrough1 : checkRuns 85 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 85 133,runSpatial i)=1958569675 := @join_run_cost 85 109 133 943869539 1014700136 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 85 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 85 157,runSpatial i)=3781421329 := @join_run_cost 85 133 157 1958569675 1822851654 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 85 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 85 181,runSpatial i)=6664876009 := @join_run_cost 85 157 181 3781421329 2883454680 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 85 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 85 205,runSpatial i)=11258753071 := @join_run_cost 85 181 205 6664876009 4593877062 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 85 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 85 229,runSpatial i)=16669783866 := @join_run_cost 85 205 229 11258753071 5411030795 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 85 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 85 253,runSpatial i)=21016228681 := @join_run_cost 85 229 253 16669783866 4346444815 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 85 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 85 277,runSpatial i)=24999985687 := @join_run_cost 85 253 277 21016228681 3983757006 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 85 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 85 301,runSpatial i)=28859560730 := @join_run_cost 85 277 301 24999985687 3859575043 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 85 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 85 325,runSpatial i)=32371812336 := @join_run_cost 85 301 325 28859560730 3512251606 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 85 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 85 349,runSpatial i)=36496977692 := @join_run_cost 85 325 349 32371812336 4125165356 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 85 288=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 85 373,runSpatial i)=43558171084 := @join_run_cost 85 349 373 36496977692 7061193392 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 85 308=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 85 393,runSpatial i)=53745267861 := @join_run_cost 85 373 393 43558171084 10187096777 (by decide) (by decide) paidThrough11 paid_run_part12

theorem runSpatial_total : (∑ i∈Ico 85 393,runSpatial i)=53745267861 := paidThrough12

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 85 393) : runChecked i := by
  have inside : i∈List.range' 85 308 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough12 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^3372≤(n^2+2*n)^4) (hi : i∈Ico 85 393) :
    |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 341 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry843.checked Registry843.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H843
