import OppermannP2.HalfTerminalFiveSharedMiddlePilot
import OppermannP2.HalfTerminalFiveSharedTailInputs

/-! Directed integer moments and variation totals for the four-row shared middle. -/

namespace OppermannP2.HalfTerminalFive.SharedMiddlePilot

open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee centeredUpperTicks centeredPrecision)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget
open private sum_range_eq_word from OppermannP2.HalfTerminalFiveMomentReceipts

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def bandCeiling (j : ℕ) : ℕ :=
  if j<4096 then receipt.ceiling (11378+j) else SharedTailWide.ceiling 0

private def fallingTicks (j : ℕ) : ℕ :=
  max (max (centeredUpperTicks (4450+j)) (centeredUpperTicks (4466+j)))
    (max (centeredUpperTicks (4482+j)) (centeredUpperTicks (4498+j)))

def momentWords : List ℕ :=
  fiveMomentWords% "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moments.txt"

private theorem moment0 : momentWordAt 4449 4096 bandCeiling 0=receiptWord momentWords 0 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 0, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 0

private theorem moment1 : momentWordAt 4449 4096 bandCeiling 1=receiptWord momentWords 1 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 1, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 1

private theorem moment2 : momentWordAt 4449 4096 bandCeiling 2=receiptWord momentWords 2 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 2, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 2

private theorem moment3 : momentWordAt 4449 4096 bandCeiling 3=receiptWord momentWords 3 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 3, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 3

private theorem moment4 : momentWordAt 4449 4096 bandCeiling 4=receiptWord momentWords 4 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 4, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 4

private theorem moment5 : momentWordAt 4449 4096 bandCeiling 5=receiptWord momentWords 5 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 5, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 5

private theorem moment6 : momentWordAt 4449 4096 bandCeiling 6=receiptWord momentWords 6 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 6, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 6

private theorem moment7 : momentWordAt 4449 4096 bandCeiling 7=receiptWord momentWords 7 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 7, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 7

private theorem moment8 : momentWordAt 4449 4096 bandCeiling 8=receiptWord momentWords 8 :=
  fiveMomentPart% 4096, momentTermAt 4449 bandCeiling 8, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 8

private theorem fall :
    receiptPart 0 4096 (fun j => (bandCeiling j-bandCeiling (j+1))*fallingTicks j)=
      receiptWord momentWords 9 :=
  fiveMomentPart% 4096, (fun j => (bandCeiling j-bandCeiling (j+1))*fallingTicks j), "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 9

private theorem rise : receiptPart 0 4096 (variationTerm bandCeiling false)=receiptWord momentWords 10 :=
  fiveMomentPart% 4096, variationTerm bandCeiling false, "data/handoff-2026-12-03/five/shared-middle/rows39-through42-moment-chunks.txt", 10

private theorem moments (r : ℕ) (live : r<9) :
    receiptWord momentWords r=momentWordAt 4449 4096 bandCeiling r := by
  interval_cases r
  · exact moment0.symm
  · exact moment1.symm
  · exact moment2.symm
  · exact moment3.symm
  · exact moment4.symm
  · exact moment5.symm
  · exact moment6.symm
  · exact moment7.symm
  · exact moment8.symm

private theorem ticks_fit (k : ℕ) : centeredUpperTicks k≤centeredPrecision := by
  unfold centeredUpperTicks
  split_ifs
  · decide
  · exact (min_le_left _ _).trans (by decide)

private theorem ticks_bound {d : ℕ} (shift : d=0 ∨ d=16 ∨ d=32 ∨ d=48) (j : ℕ) :
    centeredUpperTicks (4449+j+d+1)≤fallingTicks j ∧ fallingTicks j≤centeredPrecision := by
  refine ⟨?_,?_⟩
  · unfold fallingTicks
    rcases shift with rfl|rfl|rfl|rfl
    · rw [show 4449+j+0+1=4450+j by omega]
      exact (le_max_left _ _).trans (le_max_left _ _)
    · rw [show 4449+j+16+1=4466+j by omega]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [show 4449+j+32+1=4482+j by omega]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [show 4449+j+48+1=4498+j by omega]
      exact (le_max_right _ _).trans (le_max_right _ _)
  · exact max_le (max_le (ticks_fit _) (ticks_fit _)) (max_le (ticks_fit _) (ticks_fit _))

noncomputable def price (h d : ℕ) : ℝ :=
  momentBudget momentWords d/h+(receiptWord momentWords 9:ℝ)/h/10^12+
  (receiptWord momentWords 10:ℝ)/h/12001+6*4096

theorem cost_le_price {h d : ℕ} (height : 0<h) (shift : d=0 ∨ d=16 ∨ d=32 ∨ d=48) :
    (∑ j∈range 4096, (centeredFee (4449+j+d)
      (up (bandCeiling j) h) (up (bandCeiling (j+1)) h):ℝ)) ≤ price h d := by
  have domain (j : ℕ) (_ : j∈range 4096) :
      (0:ℝ)<((4449+j:ℕ):ℝ) ∧ ((4449+j+d:ℕ):ℝ)=((4449+j:ℕ):ℝ)+d := by
    exact ⟨by positivity, by norm_cast⟩
  have fee := centeredFee_envelope_sum_le (range 4096) (fun j => 4449+j+d)
    bandCeiling (fun j => bandCeiling (j+1)) fallingTicks (fun j => (4449+j:ℕ)) height
    (Nat.cast_nonneg (α:=ℝ) d) domain (fun j _ => ticks_bound shift j)
  have decreases : (∑ j∈range 4096, ((bandCeiling j-bandCeiling (j+1):ℕ):ℝ)*fallingTicks j)=
      (receiptWord momentWords 9:ℝ) := by
    rw [←fall,←sum_range_eq_word,Nat.cast_sum]
    simp only [Nat.cast_mul]
  have increases : (∑ j∈range 4096, ((bandCeiling (j+1)-bandCeiling j:ℕ):ℝ))=
      (receiptWord momentWords 10:ℝ) := by
    rw [←rise,←sum_range_eq_word,Nat.cast_sum]
    rfl
  rw [decreases,increases,card_range] at fee
  refine fee.trans ?_
  have polynomial := div_le_div_of_nonneg_right
    (momentBoundAt_le_budget (by decide : 0<4449) moments (Nat.cast_nonneg (α:=ℝ) d))
    (Nat.cast_nonneg (α:=ℝ) h)
  unfold price
  linarith only [polynomial]

theorem four_prices :
    price 26208 0≤92463208630 ∧ price 26224 16≤92157077234 ∧
    price 26240 32≤91852710581 ∧ price 26256 48≤91550093485 := by
  norm_num [price,momentBudget,momentWords,receiptWord,momentScale]

#print axioms cost_le_price
#print axioms four_prices

end OppermannP2.HalfTerminalFive.SharedMiddlePilot
