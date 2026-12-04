import OppermannP2.HalfTerminalQuadraticRebate800FeeRoutes

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData

open Rebate800Budget (rowLo rowHi trimAt row_bounds)
open Rebate800Schedule (count level cutAt level_late headSlot recordedStage headSlot_in headSlot_score)
open Rebate800SharedReads (Demand commonCap offer_le_of_common)

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def firstHeadScore (slot : ℕ) : ℕ := max 1600 (level slot)

private theorem head_window {k : ℕ} (first : 1600≤k) (last : k<8193) :
    firstHeadScore (headSlot k)≤k ∧ k<firstHeadScore (headSlot k)+8 := by
  refine ⟨max_le first (headSlot_score k),?_⟩
  unfold firstHeadScore headSlot
  split_ifs with small middle late
  · unfold level cutAt
    split_ifs <;> omega
  · unfold level cutAt
    split_ifs <;> omega
  · rw [level_late (j:=1312+(k-3201)/4) (by omega) (by unfold count; omega)]
    unfold cutAt
    split_ifs <;> omega
  · rw [level_late (j:=min count (2112+(k-6401)/8)) (by unfold count; omega) (min_le_left _ _)]
    unfold cutAt count
    split_ifs <;> omega

private def rowAt (lo : ℕ) : Option (Fin 544) :=
  if wide : 29504≤lo ∧ lo<31168 ∧ (lo-29504)%4=0 then some ⟨(lo-29504)/4,by omega⟩
  else if unit : 31168≤lo ∧ lo<31296 then some ⟨416+(lo-31168),by omega⟩ else none

private theorem rowAt_rowLo (i : Fin 544) : rowAt (rowLo i)=some i := by
  have inside := i.isLt
  obtain ⟨lower,_,_,_⟩ := row_bounds i
  by_cases early : i.val<416
  · have lo : rowLo i=29504+4*i.val := ite_eq_left early
    have delta : rowLo i-29504=4*i.val := by rw [lo,Nat.add_sub_cancel_left]
    have stop : rowLo i<31168 := by rw [lo]; omega
    rw [rowAt,dite_eq_left ⟨lower,stop,by rw [delta]; omega⟩]
    apply congrArg some
    apply Fin.ext
    dsimp only
    rw [delta]
    omega
  · have lo : rowLo i=31168+(i.val-416) := ite_eq_right early
    have delta : rowLo i-31168=i.val-416 := by rw [lo,Nat.add_sub_cancel_left]
    have begin : 31168≤rowLo i := by rw [lo]; omega
    have stop : rowLo i<31296 := by rw [lo]; omega
    rw [rowAt,dite_eq_right (by omega : ¬(29504≤rowLo i ∧ rowLo i<31168 ∧ (rowLo i-29504)%4=0)),
      dite_eq_left ⟨begin,stop⟩]
    apply congrArg some
    apply Fin.ext
    dsimp only
    rw [delta]
    omega

private def rowDemand (i : Fin 544) (k : ℕ) : Demand :=
  ⟨rowHi i-rowLo i,trimAt i*(fees i k+667)⟩

private def headDemandAt (slot address : ℕ) (step : Fin 8) : Option Demand :=
  let k := firstHeadScore slot+step.val
  (rowAt (33537+k-address)).bind (fun i =>
    if headSlot k=slot ∧ k<8193 ∧ k<trimAt i then some (rowDemand i k) else none)

/-- At any stage and address there are at most eight possible head requests. -/
def headDemands (slot address : ℕ) : List Demand :=
  (List.finRange 8).filterMap (headDemandAt slot address)

private theorem headDemand_mem (i : Fin 544) {k : ℕ}
    (first : 1600≤k) (last : k<8193) (inside : k<trimAt i) :
    rowDemand i k ∈ headDemands (headSlot k) (feeAddress (rowLo i) k 0) := by
  have interval := head_window first last
  let pos : Fin 8 := ⟨k-firstHeadScore (headSlot k),by omega⟩
  have posScore : firstHeadScore (headSlot k)+pos.val=k := by dsimp [pos]; omega
  obtain ⟨lo,order,hi,_⟩ := row_bounds i
  have address : 33537+k-feeAddress (rowLo i) k 0=rowLo i := by
    unfold feeAddress
    omega
  refine List.mem_filterMap.mpr ⟨pos,List.mem_finRange _,?_⟩
  simp [headDemandAt,posScore,address,rowAt_rowLo,last,inside]

/-- Check a shared integer bound for the requests at each used head address. -/
def AbsoluteHeadCaps (saved : ℕ → TerminalWords) : Prop :=
  ∀ slot ≤ count, ∀ address first rest, headDemands slot address=first::rest →
    rawOffer (saved (recordedStage slot)) address 1 ≤
      commonCap ((saved (recordedStage slot)).hard.pos address) first rest

theorem headCaps_of_absolute {saved : ℕ → TerminalWords} (caps : AbsoluteHeadCaps saved) :
    HeadCaps saved := by
  intro i k first last inside
  have used := headDemand_mem i first last inside
  match found : headDemands (headSlot k) (feeAddress (rowLo i) k 0) with
  | [] => simp only [found,List.not_mem_nil] at used
  | start::rest =>
    rw [found] at used
    exact offer_le_of_common used
      (caps _ (headSlot_in k) _ start rest found)

#print axioms headCaps_of_absolute

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData
