import OppermannP2.HalfTerminalFiveMomentBudget

/-! The directed moments and total variations of the archived common tails. -/

namespace OppermannP2.HalfTerminalFive

open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee)

set_option Elab.async false
set_option maxRecDepth 150000
set_option exponentiation.threshold 200000000
set_option maxHeartbeats 0

namespace SharedTailWide

private def fees : FeeBlocks :=
  fiveFeeBlocks% "data/handoff-2026-12-03/five/shared-tail/span16-ceilings.bin" 17663

def ceiling (j : ℕ) : ℕ := if j<17663 then fees.get j else 0

def words : List ℕ := fiveMomentWords% "data/handoff-2026-12-03/five/shared-tail/span16-totals.txt"

theorem integers : momentAndVariationWords 17663 ceiling=words :=
  fiveMomentReplay% 17663, ceiling, "data/handoff-2026-12-03/five/shared-tail/span16-chunks.txt"

private def stageTape : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/shared-tail/span16-stages.bin", 0, 17663

def stage (j : ℕ) : ℕ := StageCap.digit stageTape j

private theorem stageCap : StageCap.check 17663 2135 stageTape=true := fiveReceiptTrue%

theorem stage_bound {j : ℕ} (within : j<17663) : stage j≤2135 :=
  StageCap.digit_le_of_check (by decide) stageCap within

theorem fee_budget {h d : ℕ} (height : 0 < h) (shift : d≤2320) :
    (∑ j∈range 17663, (centeredFee (7921+j+d) (up (ceiling j) h) (up (ceiling (j+1)) h):ℝ)) ≤
      sharedTailBudget words 17663 h d :=
  sharedTailCost_le_budget integers height (by omega)

#print axioms integers
#print axioms stage_bound
#print axioms fee_budget

end SharedTailWide

namespace SharedTailNarrow

private def fees : FeeBlocks :=
  fiveFeeBlocks% "data/handoff-2026-12-03/five/shared-tail/span4-ceilings.bin" 19987

def ceiling (j : ℕ) : ℕ := if j<19987 then fees.get j else 0

def words : List ℕ := fiveMomentWords% "data/handoff-2026-12-03/five/shared-tail/span4-totals.txt"

theorem integers : momentAndVariationWords 19987 ceiling=words :=
  fiveMomentReplay% 19987, ceiling, "data/handoff-2026-12-03/five/shared-tail/span4-chunks.txt"

private def stageTape : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/shared-tail/span4-stages.bin", 0, 19987

def stage (j : ℕ) : ℕ := StageCap.digit stageTape j

private theorem stageCap : StageCap.check 19987 2329 stageTape=true := fiveReceiptTrue%

theorem stage_bound {j : ℕ} (within : j<19987) : stage j≤2329 :=
  StageCap.digit_le_of_check (by decide) stageCap within

theorem fee_budget {h d : ℕ} (height : 0 < h) (shift : d≤1180) :
    (∑ j∈range 19987, (centeredFee (7921+j+d) (up (ceiling j) h) (up (ceiling (j+1)) h):ℝ)) ≤
      sharedTailBudget words 19987 h d :=
  sharedTailCost_le_budget integers height (by omega)

#print axioms integers
#print axioms stage_bound
#print axioms fee_budget

end SharedTailNarrow

end OppermannP2.HalfTerminalFive
