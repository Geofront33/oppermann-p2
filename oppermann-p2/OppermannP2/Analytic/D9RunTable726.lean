import OppermannP2.Analytic.D9RunTable726P0

import OppermannP2.Analytic.D9RunTable726P1

import OppermannP2.Analytic.D9RunTable726P2

import OppermannP2.Analytic.D9RunTable726P3

import OppermannP2.Analytic.D9RunTable726P4

import OppermannP2.Analytic.D9RunTable726P5

import OppermannP2.Analytic.D9RunTable726P6

import OppermannP2.Analytic.D9RunTable726P7

import OppermannP2.Analytic.D9RunTable726P8

import OppermannP2.Analytic.D9RunTable726P9

import OppermannP2.Analytic.D9RunTable726P10

import OppermannP2.Analytic.D9RunTable726P11

namespace OppermannP2.D9Terminal.H726

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 70 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 70 94,runSpatial i)=1676832384 := paid_run_part0

private theorem checkedThrough1 : checkRuns 70 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 70 118,runSpatial i)=3940408973 := @join_run_cost 70 94 118 1676832384 2263576589 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 70 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 70 142,runSpatial i)=8672192207 := @join_run_cost 70 118 142 3940408973 4731783234 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 70 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 70 166,runSpatial i)=17142975717 := @join_run_cost 70 142 166 8672192207 8470783510 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 70 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 70 190,runSpatial i)=31605601580 := @join_run_cost 70 166 190 17142975717 14462625863 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 70 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 70 214,runSpatial i)=44445609783 := @join_run_cost 70 190 214 31605601580 12840008203 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 70 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 70 238,runSpatial i)=56256118743 := @join_run_cost 70 214 238 44445609783 11810508960 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 70 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 70 262,runSpatial i)=67265576561 := @join_run_cost 70 238 262 56256118743 11009457818 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 70 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 70 286,runSpatial i)=77013347802 := @join_run_cost 70 262 286 67265576561 9747771241 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 70 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 70 310,runSpatial i)=92753345641 := @join_run_cost 70 286 310 77013347802 15739997839 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 70 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 70 334,runSpatial i)=122474320202 := @join_run_cost 70 310 334 92753345641 29720974561 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 70 267=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 70 337,runSpatial i)=127665539663 := @join_run_cost 70 334 337 122474320202 5191219461 (by decide) (by decide) paidThrough10 paid_run_part11

theorem runSpatial_total : (∑ i∈Ico 70 337,runSpatial i)=127665539663 := paidThrough11

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 70 337) : runChecked i := by
  have inside : i∈List.range' 70 267 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough11 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^2904≤(n^2+2*n)^4) (hi : i∈Ico 70 337) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 282 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry726.checked Registry726.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H726
