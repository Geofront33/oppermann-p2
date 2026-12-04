import OppermannP2.HalfTerminalFiveSharedMiddle
import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveSharedLimitCheck

/-! The same middle observations serve the four rows beginning at score 26608. -/

namespace OppermannP2.HalfTerminalFive.SharedMiddlePilot

set_option Elab.async false
set_option maxRecDepth 45000
set_option exponentiation.threshold 30000000
set_option maxHeartbeats 0

private def stageWords : FeeBlocks :=
  fiveFeeBlocks% "data/handoff-2026-12-03/five/shared-middle/rows39-through42-stages.bin" 4096

private def ceilingWords : FeeBlocks :=
  fiveFeeBlocks% "data/handoff-2026-12-03/five/shared-middle/rows39-through42-ceilings.bin" 4096

private def stage (j : ℕ) : ℕ := stageWords.get j

private def ceiling (j : ℕ) : ℕ := ceilingWords.get j

private def eligible : Bool :=
  (List.range 4096).all fun j =>
    let q := stage j
    decide (q ≤ 2247 ∧ (if q=0 then 0 else Layout.level q) ≤ firstReaderScore 26608 16 (11378+j))

private theorem eligibility : eligible=true := fiveReceiptTrue%

private theorem archived :
    sharedLimitCheck LimitArchive.bank 16 11378 stage ceiling 0 4096=true :=
  fiveSharedLimitCheck% LimitArchive.bank, 16, 11378, stage, ceiling, 4096

def receipt : SharedMiddle LimitArchive.limits 26608 16 11378 15474 2247 where
  stage a := stage (a-11378)
  ceiling a := ceiling (a-11378)
  receipt a early below := by
    have inside : a-11378<4096 := by omega
    have atRange : a-11378∈List.range 4096 := List.mem_range.mpr inside
    obtain ⟨cap,level⟩ := of_decide_eq_true (List.all_eq_true.mp eligibility _ atRange)
    rw [Nat.add_sub_of_le early] at level
    have exactLevel : (if stage (a-11378)=0 then 0 else Layout.level (stage (a-11378))) =
        stageLevel (stage (a-11378)) := by
      split_ifs with initial
      · rw [initial]
        rfl
      · exact (stageLevel_eq_layout (by omega)).symm
    rw [exactLevel] at level
    have bound := sharedLimitCheck_sound (j:=a-11378) (Nat.zero_le _) (by simpa using inside) archived
    rw [Nat.add_sub_of_le early] at bound
    exact ⟨cap,level,bound⟩

#print axioms receipt

end OppermannP2.HalfTerminalFive.SharedMiddlePilot
