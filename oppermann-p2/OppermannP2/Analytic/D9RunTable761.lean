import OppermannP2.Analytic.D9RunTable761P0

import OppermannP2.Analytic.D9RunTable761P1

import OppermannP2.Analytic.D9RunTable761P2

import OppermannP2.Analytic.D9RunTable761P3

import OppermannP2.Analytic.D9RunTable761P4

import OppermannP2.Analytic.D9RunTable761P5

import OppermannP2.Analytic.D9RunTable761P6

import OppermannP2.Analytic.D9RunTable761P7

import OppermannP2.Analytic.D9RunTable761P8

import OppermannP2.Analytic.D9RunTable761P9

import OppermannP2.Analytic.D9RunTable761P10

import OppermannP2.Analytic.D9RunTable761P11

namespace OppermannP2.D9Terminal.H761

open Finset Real BrunBudget D9CoarseProfile

open BrunMarkedAdapter (sieveSign)

open HighMarkedRosser (upperModuli weight)

open HalfTable (halfTableVolume)

open LegendreP2.DyadicPrimeMass (Theta4)

set_option maxRecDepth 50000

set_option maxHeartbeats 0

set_option Elab.async false

private theorem checkedThrough0 : checkRuns 83 24=true := checked_run_part0

private theorem paidThrough0 : (∑ i∈Ico 83 107,runSpatial i)=5278453261 := paid_run_part0

private theorem checkedThrough1 : checkRuns 83 48=true := join_run_checks checkedThrough0 checked_run_part1

private theorem paidThrough1 : (∑ i∈Ico 83 131,runSpatial i)=12482269721 := @join_run_cost 83 107 131 5278453261 7203816460 (by decide) (by decide) paidThrough0 paid_run_part1

private theorem checkedThrough2 : checkRuns 83 72=true := join_run_checks checkedThrough1 checked_run_part2

private theorem paidThrough2 : (∑ i∈Ico 83 155,runSpatial i)=25064455246 := @join_run_cost 83 131 155 12482269721 12582185525 (by decide) (by decide) paidThrough1 paid_run_part2

private theorem checkedThrough3 : checkRuns 83 96=true := join_run_checks checkedThrough2 checked_run_part3

private theorem paidThrough3 : (∑ i∈Ico 83 179,runSpatial i)=43852171977 := @join_run_cost 83 155 179 25064455246 18787716731 (by decide) (by decide) paidThrough2 paid_run_part3

private theorem checkedThrough4 : checkRuns 83 120=true := join_run_checks checkedThrough3 checked_run_part4

private theorem paidThrough4 : (∑ i∈Ico 83 203,runSpatial i)=64316548063 := @join_run_cost 83 179 203 43852171977 20464376086 (by decide) (by decide) paidThrough3 paid_run_part4

private theorem checkedThrough5 : checkRuns 83 144=true := join_run_checks checkedThrough4 checked_run_part5

private theorem paidThrough5 : (∑ i∈Ico 83 227,runSpatial i)=80546795947 := @join_run_cost 83 203 227 64316548063 16230247884 (by decide) (by decide) paidThrough4 paid_run_part5

private theorem checkedThrough6 : checkRuns 83 168=true := join_run_checks checkedThrough5 checked_run_part6

private theorem paidThrough6 : (∑ i∈Ico 83 251,runSpatial i)=95005594921 := @join_run_cost 83 227 251 80546795947 14458798974 (by decide) (by decide) paidThrough5 paid_run_part6

private theorem checkedThrough7 : checkRuns 83 192=true := join_run_checks checkedThrough6 checked_run_part7

private theorem paidThrough7 : (∑ i∈Ico 83 275,runSpatial i)=108490896990 := @join_run_cost 83 251 275 95005594921 13485302069 (by decide) (by decide) paidThrough6 paid_run_part7

private theorem checkedThrough8 : checkRuns 83 216=true := join_run_checks checkedThrough7 checked_run_part8

private theorem paidThrough8 : (∑ i∈Ico 83 299,runSpatial i)=120375734869 := @join_run_cost 83 275 299 108490896990 11884837879 (by decide) (by decide) paidThrough7 paid_run_part8

private theorem checkedThrough9 : checkRuns 83 240=true := join_run_checks checkedThrough8 checked_run_part9

private theorem paidThrough9 : (∑ i∈Ico 83 323,runSpatial i)=138254595941 := @join_run_cost 83 299 323 120375734869 17878861072 (by decide) (by decide) paidThrough8 paid_run_part9

private theorem checkedThrough10 : checkRuns 83 264=true := join_run_checks checkedThrough9 checked_run_part10

private theorem paidThrough10 : (∑ i∈Ico 83 347,runSpatial i)=169518723665 := @join_run_cost 83 323 347 138254595941 31264127724 (by decide) (by decide) paidThrough9 paid_run_part10

private theorem checkedThrough11 : checkRuns 83 269=true := join_run_checks checkedThrough10 checked_run_part11

private theorem paidThrough11 : (∑ i∈Ico 83 352,runSpatial i)=178881214714 := @join_run_cost 83 347 352 169518723665 9362491049 (by decide) (by decide) paidThrough10 paid_run_part11

theorem runSpatial_total : (∑ i∈Ico 83 352,runSpatial i)=178881214714 := paidThrough11

theorem runChecked_of_mem {i : ℕ} (hi : i∈Ico 83 352) : runChecked i := by
  have inside : i∈List.range' 83 269 := List.mem_range'_1.mpr (mem_Ico.mp hi)
  exact of_decide_eq_true (List.all_eq_true.mp checkedThrough11 i inside)

theorem runSpatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^3044≤(n^2+2*n)^4) (hi : i∈Ico 83 352) :
    |halfTentRectangle n A (upperModuli 333 (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (runSpatial i)*halfTableVolume n 333 := by
  have checked_i := runChecked_of_mem hi
  apply RunReceipt.spatialWord_sound Registry761.checked Registry761.lookup physicalProfile checked_i.2
    theta (by decide) (show i∈anchor.bits from hi) checked_i.1 hn side height
  intro r hr
  have levelLarge : 9 ≤ level i := checked_i.1
  have live : r < (level i+3)/4-2 := by unfold lastBit at hr; omega
  have supported := modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
    physicalProfile (fun _ low high => physical_support theta low high (profile_level_fit i))
  exact supported

#print axioms runSpatial_total
#print axioms runSpatial_sound

end OppermannP2.D9Terminal.H761
