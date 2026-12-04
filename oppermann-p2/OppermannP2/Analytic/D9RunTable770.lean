import OppermannP2.Analytic.D9RunTable770P0

import OppermannP2.Analytic.D9RunTable770P1

import OppermannP2.Analytic.D9RunTable770P2

import OppermannP2.Analytic.D9RunTable770P3

import OppermannP2.Analytic.D9RunTable770P4

import OppermannP2.Analytic.D9RunTable770P5

import OppermannP2.Analytic.D9RunTable770P6

import OppermannP2.Analytic.D9RunTable770P7

import OppermannP2.Analytic.D9RunTable770P8

import OppermannP2.Analytic.D9RunTable770P9

import OppermannP2.Analytic.D9RunTable770P10

import OppermannP2.Analytic.D9RunTable770P11

namespace OppermannP2.D9Terminal.H770

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 83 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 83 107,runSpatial i)=4903505056 := paid_run_part0

private theorem checkedThrough1 : checkRuns 83 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 83 131,runSpatial i)=11621951177 := @join_run_cost 83 107 131 4903505056 6718446121 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 83 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 83 155,runSpatial i)=22710843603 := @join_run_cost 83 131 155 11621951177 11088892426 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 83 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 83 179,runSpatial i)=40164219853 := @join_run_cost 83 155 179 22710843603 17453376250 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 83 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 83 203,runSpatial i)=59538632270 := @join_run_cost 83 179 203 40164219853 19374412417 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 83 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 83 227,runSpatial i)=75211494876 := @join_run_cost 83 203 227 59538632270 15672862606 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 83 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 83 251,runSpatial i)=89353247867 := @join_run_cost 83 227 251 75211494876 14141752991 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 83 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 83 275,runSpatial i)=102591182189 := @join_run_cost 83 251 275 89353247867 13237934322 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 83 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 83 299,runSpatial i)=114792215585 := @join_run_cost 83 275 299 102591182189 12201033396 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 83 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 83 323,runSpatial i)=130204880695 := @join_run_cost 83 299 323 114792215585 15412665110 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 83 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 83 347,runSpatial i)=158398538390 := @join_run_cost 83 323 347 130204880695 28193657695 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 83 274=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 83 357,runSpatial i)=176146730136 := @join_run_cost 83 347 357 158398538390 17748191746 (by decide) (by decide) paidThrough10 paid_run_part11

theorem runSpatial_total : (∑ i∈Ico 83 357,runSpatial i)=176146730136 := paidThrough11

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 83 357) : runChecked i := by
  have inside : i∈List.range' 83 274 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough11 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^3080≤(n^2+2*n)^4) (hi : i∈Ico 83 357) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 333 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry770.checked Registry770.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H770
