import OppermannP2.Analytic.D9RunTable836P0

import OppermannP2.Analytic.D9RunTable836P1

import OppermannP2.Analytic.D9RunTable836P2

import OppermannP2.Analytic.D9RunTable836P3

import OppermannP2.Analytic.D9RunTable836P4

import OppermannP2.Analytic.D9RunTable836P5

import OppermannP2.Analytic.D9RunTable836P6

import OppermannP2.Analytic.D9RunTable836P7

import OppermannP2.Analytic.D9RunTable836P8

import OppermannP2.Analytic.D9RunTable836P9

import OppermannP2.Analytic.D9RunTable836P10

import OppermannP2.Analytic.D9RunTable836P11

import OppermannP2.Analytic.D9RunTable836P12

namespace OppermannP2.D9Terminal.H836

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 84 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 84 108,runSpatial i)=933840271 := paid_run_part0

private theorem checkedThrough1 : checkRuns 84 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 84 132,runSpatial i)=1927270826 := @join_run_cost 84 108 132 933840271 993430555 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 84 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 84 156,runSpatial i)=3816262740 := @join_run_cost 84 132 156 1927270826 1888991914 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 84 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 84 180,runSpatial i)=6742357807 := @join_run_cost 84 156 180 3816262740 2926095067 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 84 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 84 204,runSpatial i)=11504368418 := @join_run_cost 84 180 204 6742357807 4762010611 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 84 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 84 228,runSpatial i)=16724202171 := @join_run_cost 84 204 228 11504368418 5219833753 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 84 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 84 252,runSpatial i)=21079231999 := @join_run_cost 84 228 252 16724202171 4355029828 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 84 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 84 276,runSpatial i)=25253741375 := @join_run_cost 84 252 276 21079231999 4174509376 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 84 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 84 300,runSpatial i)=29192690311 := @join_run_cost 84 276 300 25253741375 3938948936 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 84 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 84 324,runSpatial i)=32770391919 := @join_run_cost 84 300 324 29192690311 3577701608 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 84 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 84 348,runSpatial i)=37287892115 := @join_run_cost 84 324 348 32770391919 4517500196 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 84 288=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 84 372,runSpatial i)=45077143892 := @join_run_cost 84 348 372 37287892115 7789251777 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 84 306=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 84 390,runSpatial i)=55036880731 := @join_run_cost 84 372 390 45077143892 9959736839 (by decide) (by decide) paidThrough11 paid_run_part12

theorem runSpatial_total : (∑ i∈Ico 84 390,runSpatial i)=55036880731 := paidThrough12

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 84 390) : runChecked i := by
  have inside : i∈List.range' 84 306 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough12 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^3344≤(n^2+2*n)^4) (hi : i∈Ico 84 390) :
    |halfTentRectangle n A (upperModuli 339 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 339 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry836.checked Registry836.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H836
