import OppermannP2.HalfTerminalFiveSharedBatch
namespace FiveAffineHeadPilot

open OppermannP2 OppermannP2.HalfTerminalFive OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)
open private receiptLevel receiptLevel_eq from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 45000

private theorem head_claim {i span count k : ℕ} (head : ℕ → ℕ) (heads : ℕ → ℕ)
    (live : i < 442) (rowWidth : rowRight i-rowLeft i=span)
    (stages : SharedReceipts.checkStages heads cap 1664 count=true)
    (checked : sharedLimitCheck LimitArchive.bank span (referenceAddress (rowLeft i) 1664)
      (fun j => heads (1664+j)) (fun j => head (1664+j)*(rowRight i-416)) 0 count=true)
    (active : 1664 ≤ k) (within : k < 1664+count) (below : k < rowRight i-416) :
    heads k ≤ cap ∧ rowClaim (rowLeft i) (rowRight i) k head heads LimitArchive.limits := by
  have included : k∈List.range' 1664 count := List.mem_range'_1.mpr ⟨active,within⟩
  have accepted := of_decide_eq_true (List.all_eq_true.mp stages k included)
  apply rowClaim_of_receipt live le_rfl active below accepted.1
    (fun _ => (receiptLevel_eq _).ge.trans accepted.2)
  have fit : k-1664 < 0+count := by omega
  have lookup := sharedLimitCheck_sound (j:=k-1664) (Nat.zero_le _) fit checked
  rw [Nat.add_sub_of_le active] at lookup
  have same : referenceAddress (rowLeft i) 1664+(k-1664)=referenceAddress (rowLeft i) k := by
    unfold referenceAddress
    omega
  rw [same] at lookup
  rw [rowWidth]
  exact lookup

theorem check_row_at {i j base span first start midCount headCount : ℕ}
    (head : ℕ → ℕ) (heads midCeiling tailCeiling : ℕ → ℕ)
    (live : i < 442) (left : rowLeft i=base+span*j) (rowWidth : rowRight i-rowLeft i=span)
    (middle : SharedMiddle LimitArchive.limits base span first (sharedStart span) cap)
    (tail : SharedTail LimitArchive.limits span cap)
    (starts : referenceAddress (rowLeft i) start=first) (ends : first+midCount=sharedStart span)
    (headLength : 1664+headCount=start)
    (middleRead : ∀ k < midCount, middle.ceiling (first+k)=midCeiling k)
    (tailRead : ∀ k, tail.ceiling (sharedStart span+k)=tailCeiling k)
    (headStages : SharedReceipts.checkStages heads cap 1664 headCount=true)
    (headLimits : sharedLimitCheck LimitArchive.bank span (referenceAddress (rowLeft i) 1664)
      (fun k => heads (1664+k)) (fun k => head (1664+k)*(rowRight i-416)) 0 headCount=true) :
    checkRowThrough (rowLeft i) (rowRight i) cap
      (fees (rowRight i-416) start midCount head midCeiling tailCeiling)
      (stages (rowLeft i) (rowRight i) first heads middle.stage tail.stage) LimitArchive.limits=true := by
  have headOk k (active : 1664 ≤ k) (below : k < rowRight i-416)
      (early : referenceAddress (rowLeft i) k < first) :
      heads k ≤ cap ∧ rowClaim (rowLeft i) (rowRight i) k head heads LimitArchive.limits := by
    have atScore : k < 1664+headCount := by
      unfold referenceAddress at starts early
      omega
    exact head_claim head heads live rowWidth headStages headLimits active atScore below
  have checked := checkRowThrough_of_sharedMiddle_and_tail (i:=i) live le_rfl left rowWidth
    middle tail head heads headOk
  have price : fees (rowRight i-416) start midCount head midCeiling tailCeiling =
      useSharedTail (rowLeft i) (rowRight i)
        (useSharedMiddle (rowLeft i) first head (fun a => up (middle.ceiling a) (rowRight i-416)))
        (fun a => up (tail.ceiling a) (rowRight i-416)) := by
    funext k
    unfold fees useSharedTail useSharedMiddle
    dsimp only
    rw [rowWidth]
    have address := starts
    unfold referenceAddress at address ⊢
    by_cases late : start+midCount ≤ k
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [show 33536-rowLeft i+(k+1)=sharedStart span+(k-(start+midCount)) by omega, tailRead]
    · rw [ite_eq_right (by omega : ¬sharedStart span ≤ 33536-rowLeft i+(k+1))]
      by_cases mid : start ≤ k
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [show 33536-rowLeft i+(k+1)=first+(k-start) by omega, middleRead _ (by omega)]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rw [price]
  exact checked


end FiveAffineHeadPilot
