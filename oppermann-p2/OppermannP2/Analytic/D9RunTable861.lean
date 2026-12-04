import OppermannP2.Analytic.D9RunTable861P0

import OppermannP2.Analytic.D9RunTable861P1

import OppermannP2.Analytic.D9RunTable861P2

import OppermannP2.Analytic.D9RunTable861P3

import OppermannP2.Analytic.D9RunTable861P4

import OppermannP2.Analytic.D9RunTable861P5

import OppermannP2.Analytic.D9RunTable861P6

import OppermannP2.Analytic.D9RunTable861P7

import OppermannP2.Analytic.D9RunTable861P8

import OppermannP2.Analytic.D9RunTable861P9

import OppermannP2.Analytic.D9RunTable861P10

import OppermannP2.Analytic.D9RunTable861P11

import OppermannP2.Analytic.D9RunTable861P12

import OppermannP2.Analytic.D9RunTable861P13

namespace OppermannP2.D9Terminal.H861

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 85 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 85 109,runSpatial i)=1696979480 := paid_run_part0

private theorem checkedThrough1 : checkRuns 85 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 85 133,runSpatial i)=3671929616 := @join_run_cost 85 109 133 1696979480 1974950136 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 85 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 85 157,runSpatial i)=6868836432 := @join_run_cost 85 133 157 3671929616 3196906816 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 85 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 85 181,runSpatial i)=12101781557 := @join_run_cost 85 157 181 6868836432 5232945125 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 85 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 85 205,runSpatial i)=20234526520 := @join_run_cost 85 181 205 12101781557 8132744963 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 85 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 85 229,runSpatial i)=32111403666 := @join_run_cost 85 205 229 20234526520 11876877146 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 85 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 85 253,runSpatial i)=41984440518 := @join_run_cost 85 229 253 32111403666 9873036852 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 85 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 85 277,runSpatial i)=50914176230 := @join_run_cost 85 253 277 41984440518 8929735712 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 85 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 85 301,runSpatial i)=59655387366 := @join_run_cost 85 277 301 50914176230 8741211136 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 85 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 85 325,runSpatial i)=67648404409 := @join_run_cost 85 301 325 59655387366 7993017043 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 85 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 85 349,runSpatial i)=75045728530 := @join_run_cost 85 325 349 67648404409 7397324121 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 85 288=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 85 373,runSpatial i)=91432108097 := @join_run_cost 85 349 373 75045728530 16386379567 (by decide) (by decide) paidThrough10 paid_run_part11

private theorem checkedThrough12 : checkRuns 85 312=true := join_run_checks checkedThrough11 checked_run_part12

private theorem paidThrough12 : (∑ i∈Ico 85 397,runSpatial i)=117980920893 := @join_run_cost 85 373 397 91432108097 26548812796 (by decide) (by decide) paidThrough11 paid_run_part12

private theorem checkedThrough13 : checkRuns 85 318=true := join_run_checks checkedThrough12 checked_run_part13

private theorem paidThrough13 : (∑ i∈Ico 85 403,runSpatial i)=127825596522 := @join_run_cost 85 397 403 117980920893 9844675629 (by decide) (by decide) paidThrough12 paid_run_part13

theorem runSpatial_total : (∑ i∈Ico 85 403,runSpatial i)=127825596522 := paidThrough13

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 85 403) : runChecked i := by
  have inside : i∈List.range' 85 318 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough13 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^3444≤(n^2+2*n)^4) (hi : i∈Ico 85 403) :
    |halfTentRectangle n A (upperModuli 341 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 341 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry861.checked Registry861.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H861
