import OppermannP2.Analytic.D9RunTable824P0

import OppermannP2.Analytic.D9RunTable824P1

import OppermannP2.Analytic.D9RunTable824P2

import OppermannP2.Analytic.D9RunTable824P3

import OppermannP2.Analytic.D9RunTable824P4

import OppermannP2.Analytic.D9RunTable824P5

import OppermannP2.Analytic.D9RunTable824P6

import OppermannP2.Analytic.D9RunTable824P7

import OppermannP2.Analytic.D9RunTable824P8

import OppermannP2.Analytic.D9RunTable824P9

import OppermannP2.Analytic.D9RunTable824P10

import OppermannP2.Analytic.D9RunTable824P11

import OppermannP2.Analytic.D9RunTable824P12

namespace OppermannP2.D9Terminal.H824

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 83 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 83 107,runSpatial i)=1786909732 := paid_run_part0

private theorem checkedThrough1 : checkRuns 83 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 83 131,runSpatial i)=3898557497 := @join_run_cost 83 107 131 1786909732 2111647765 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 83 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 83 155,runSpatial i)=8081133471 := @join_run_cost 83 131 155 3898557497 4182575974 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 83 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 83 179,runSpatial i)=14719752837 := @join_run_cost 83 155 179 8081133471 6638619366 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 83 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 83 203,runSpatial i)=25498801879 := @join_run_cost 83 179 203 14719752837 10779049042 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 83 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 83 227,runSpatial i)=37616994452 := @join_run_cost 83 203 227 25498801879 12118192573 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 83 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 83 251,runSpatial i)=47717470895 := @join_run_cost 83 227 251 37616994452 10100476443 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 83 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 83 275,runSpatial i)=56687049929 := @join_run_cost 83 251 275 47717470895 8969579034 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 83 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 83 299,runSpatial i)=65312957948 := @join_run_cost 83 275 299 56687049929 8625908019 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 83 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 83 323,runSpatial i)=73182897299 := @join_run_cost 83 299 323 65312957948 7869939351 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 83 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 83 347,runSpatial i)=82897179691 := @join_run_cost 83 323 347 73182897299 9714282392 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 83 288=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 83 371,runSpatial i)=99518490993 := @join_run_cost 83 347 371 82897179691 16621311302 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 83 300=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 83 383,runSpatial i)=112155177202 := @join_run_cost 83 371 383 99518490993 12636686209 (by decide) (by decide) paidThrough11 paid_run_part12

theorem runSpatial_total : (∑ i∈Ico 83 383,runSpatial i)=112155177202 := paidThrough12

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 83 383) : runChecked i := by
  have inside : i∈List.range' 83 300 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough12 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^3296≤(n^2+2*n)^4) (hi : i∈Ico 83 383) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 333 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry824.checked Registry824.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H824
