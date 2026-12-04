import OppermannP2.Analytic.D9RunTable689P0

import OppermannP2.Analytic.D9RunTable689P1

import OppermannP2.Analytic.D9RunTable689P2

import OppermannP2.Analytic.D9RunTable689P3

import OppermannP2.Analytic.D9RunTable689P4

import OppermannP2.Analytic.D9RunTable689P5

import OppermannP2.Analytic.D9RunTable689P6

import OppermannP2.Analytic.D9RunTable689P7

import OppermannP2.Analytic.D9RunTable689P8

import OppermannP2.Analytic.D9RunTable689P9

import OppermannP2.Analytic.D9RunTable689P10

namespace OppermannP2.D9Terminal.H689

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 70 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 70 94,runSpatial i)=3035765008 := paid_run_part0

private theorem checkedThrough1 : checkRuns 70 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 70 118,runSpatial i)=7636822650 := @join_run_cost 70 94 118 3035765008 4601057642 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 70 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 70 142,runSpatial i)=16553192384 := @join_run_cost 70 118 142 7636822650 8916369734 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 70 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 70 166,runSpatial i)=31856043749 := @join_run_cost 70 142 166 16553192384 15302851365 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 70 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 70 190,runSpatial i)=50136280449 := @join_run_cost 70 166 190 31856043749 18280236700 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 70 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 70 214,runSpatial i)=64149040867 := @join_run_cost 70 190 214 50136280449 14012760418 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 70 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 70 238,runSpatial i)=77512760466 := @join_run_cost 70 214 238 64149040867 13363719599 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 70 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 70 262,runSpatial i)=89905456877 := @join_run_cost 70 238 262 77512760466 12392696411 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 70 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 70 286,runSpatial i)=103855701912 := @join_run_cost 70 262 286 89905456877 13950245035 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 70 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 70 310,runSpatial i)=130855513076 := @join_run_cost 70 286 310 103855701912 26999811164 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 70 247=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 70 317,runSpatial i)=143509504564 := @join_run_cost 70 310 317 130855513076 12653991488 (by decide) (by decide) paidThrough9 paid_run_part10

theorem runSpatial_total : (∑ i∈Ico 70 317,runSpatial i)=143509504564 := paidThrough10

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 70 317) : runChecked i := by
  have inside : i∈List.range' 70 247 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough10 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^2756≤(n^2+2*n)^4) (hi : i∈Ico 70 317) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 282 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry689.checked Registry689.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H689
