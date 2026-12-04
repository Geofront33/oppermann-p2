import OppermannP2.Analytic.D9RunTable809P0

import OppermannP2.Analytic.D9RunTable809P1

import OppermannP2.Analytic.D9RunTable809P2

import OppermannP2.Analytic.D9RunTable809P3

import OppermannP2.Analytic.D9RunTable809P4

import OppermannP2.Analytic.D9RunTable809P5

import OppermannP2.Analytic.D9RunTable809P6

import OppermannP2.Analytic.D9RunTable809P7

import OppermannP2.Analytic.D9RunTable809P8

import OppermannP2.Analytic.D9RunTable809P9

import OppermannP2.Analytic.D9RunTable809P10

import OppermannP2.Analytic.D9RunTable809P11

import OppermannP2.Analytic.D9RunTable809P12

namespace OppermannP2.D9Terminal.H809

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 83 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 83 107,runSpatial i)=2885717449 := paid_run_part0

private theorem checkedThrough1 : checkRuns 83 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 83 131,runSpatial i)=6717609659 := @join_run_cost 83 107 131 2885717449 3831892210 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 83 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 83 155,runSpatial i)=13367106238 := @join_run_cost 83 131 155 6717609659 6649496579 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 83 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 83 179,runSpatial i)=23831739009 := @join_run_cost 83 155 179 13367106238 10464632771 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 83 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 83 203,runSpatial i)=39978615253 := @join_run_cost 83 179 203 23831739009 16146876244 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 83 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 83 227,runSpatial i)=56345809124 := @join_run_cost 83 203 227 39978615253 16367193871 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 83 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 83 251,runSpatial i)=70266259927 := @join_run_cost 83 227 251 56345809124 13920450803 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 83 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 83 275,runSpatial i)=82951743507 := @join_run_cost 83 251 275 70266259927 12685483580 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 83 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 83 299,runSpatial i)=94889420244 := @join_run_cost 83 275 299 82951743507 11937676737 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 83 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 83 323,runSpatial i)=105309873213 := @join_run_cost 83 299 323 94889420244 10420452969 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 83 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 83 347,runSpatial i)=124964863261 := @join_run_cost 83 323 347 105309873213 19654990048 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 83 288=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 83 371,runSpatial i)=158685060382 := @join_run_cost 83 347 371 124964863261 33720197121 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 83 296=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 83 379,runSpatial i)=177252446837 := @join_run_cost 83 371 379 158685060382 18567386455 (by decide) (by decide) paidThrough11 paid_run_part12

theorem runSpatial_total : (∑ i∈Ico 83 379,runSpatial i)=177252446837 := paidThrough12

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 83 379) : runChecked i := by
  have inside : i∈List.range' 83 296 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough12 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^3236≤(n^2+2*n)^4) (hi : i∈Ico 83 379) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 333 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry809.checked Registry809.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H809
