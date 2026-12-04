import OppermannP2.Analytic.D9RunTable926WideP0

import OppermannP2.Analytic.D9RunTable926WideP1

import OppermannP2.Analytic.D9RunTable926WideP2

import OppermannP2.Analytic.D9RunTable926WideP3

import OppermannP2.Analytic.D9RunTable926WideP4

import OppermannP2.Analytic.D9RunTable926WideP5

import OppermannP2.Analytic.D9RunTable926WideP6

import OppermannP2.Analytic.D9RunTable926WideP7

import OppermannP2.Analytic.D9RunTable926WideP8

import OppermannP2.Analytic.D9RunTable926WideP9

import OppermannP2.Analytic.D9RunTable926WideP10

import OppermannP2.Analytic.D9RunTable926WideP11

import OppermannP2.Analytic.D9RunTable926WideP12

import OppermannP2.Analytic.D9RunTable926WideP13

import OppermannP2.Analytic.D9RunTable926WideP14

namespace OppermannP2.D9Terminal.H926Wide

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 93 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 93 117,runSpatial i)=4517701877 := paid_run_part0

private theorem checkedThrough1 : checkRuns 93 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 93 141,runSpatial i)=7419600071 := @join_run_cost 93 117 141 4517701877 2901898194 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 93 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 93 165,runSpatial i)=11310554146 := @join_run_cost 93 141 165 7419600071 3890954075 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 93 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 93 189,runSpatial i)=18894378855 := @join_run_cost 93 165 189 11310554146 7583824709 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 93 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 93 213,runSpatial i)=30785267781 := @join_run_cost 93 189 213 18894378855 11890888926 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 93 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 93 237,runSpatial i)=50881136323 := @join_run_cost 93 213 237 30785267781 20095868542 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 93 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 93 261,runSpatial i)=71033893839 := @join_run_cost 93 237 261 50881136323 20152757516 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 93 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 93 285,runSpatial i)=85595172364 := @join_run_cost 93 261 285 71033893839 14561278525 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 93 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 93 309,runSpatial i)=96764668022 := @join_run_cost 93 285 309 85595172364 11169495658 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 93 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 93 333,runSpatial i)=106592003397 := @join_run_cost 93 309 333 96764668022 9827335375 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 93 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 93 357,runSpatial i)=116621405012 := @join_run_cost 93 333 357 106592003397 10029401615 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 93 288=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 93 381,runSpatial i)=129928561694 := @join_run_cost 93 357 381 116621405012 13307156682 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 93 312=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 93 405,runSpatial i)=154803663120 := @join_run_cost 93 381 405 129928561694 24875101426 (by decide) (by decide) paidThrough11 paid_run_part12

private theorem checkedThrough13 : checkRuns 93 336=true := join_run_checks checkedThrough12 checked_run_part13

private theorem paidThrough13 : (∑ i∈Ico 93 429,runSpatial i)=196708240013 := @join_run_cost 93 405 429 154803663120 41904576893 (by decide) (by decide) paidThrough12 paid_run_part13

private theorem checkedThrough14 : checkRuns 93 343=true := join_run_checks checkedThrough13 checked_run_part14

private theorem paidThrough14 : (∑ i∈Ico 93 436,runSpatial i)=213903760529 := @join_run_cost 93 429 436 196708240013 17195520516 (by decide) (by decide) paidThrough13 paid_run_part14

theorem runSpatial_total : (∑ i∈Ico 93 436,runSpatial i)=213903760529 := paidThrough14

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 93 436) : runChecked i := by
  have inside : i∈List.range' 93 343 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough14 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^3704≤(n^2+2*n)^4) (hi : i∈Ico 93 436) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 374 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry926Wide.checked Registry926Wide.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H926Wide
