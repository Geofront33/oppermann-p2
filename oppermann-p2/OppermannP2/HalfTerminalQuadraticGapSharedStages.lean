import OppermannP2.HalfTerminalQuadraticGapSharedRoutes
import OppermannP2.HalfTerminalFiveReceiptArithmetic

/-! One table of eligible observation stages for all 327 common tails. -/

namespace OppermannP2.HalfTerminalQuadratic.BridgeTail

set_option Elab.async false
set_option maxRecDepth 45000
set_option exponentiation.threshold 2000000

def layoutScore (j : ℕ) : ℕ :=
  if j=0 then 0
  else if j≤608 then 1600+2*j
  else if j≤704 then 2816+4*(j-608)
  else 3202+2*(j-704)

theorem layoutScore_mono : Monotone layoutScore := by
  intro i j ordered
  unfold layoutScore
  split_ifs <;> omega

private def selectedStageWords : ℕ :=
  fiveStages% "data/handoff-2026-12-03/quadratic/common-tail-stages.bin", 0, 19800

private def archiveScoreWords : ℕ :=
  fiveStages% "data/handoff-2026-12-03/quadratic/common-tail-stage-levels.bin", 0, 4304

def stage (i : ℕ) : ℕ := HalfTerminalFive.StageCap.digit selectedStageWords i

def archiveScore (j : ℕ) : ℕ := HalfTerminalFive.StageCap.digit archiveScoreWords j

private theorem stageCap : HalfTerminalFive.StageCap.check 19800 2889 selectedStageWords=true :=
  fiveReceiptTrue%

private def sameLayout : Bool :=
  (List.range 4304).all fun j => decide (archiveScore j=layoutScore j)

private theorem checkedLayout : sameLayout=true := fiveReceiptTrue%

theorem archiveScore_eq_layout {j : ℕ} (within : j<4304) : archiveScore j=layoutScore j :=
  of_decide_eq_true (List.all_eq_true.mp checkedLayout _ (List.mem_range.mpr within))

theorem stage_bound {j : ℕ} (within : j<19800) : stage j≤2889 :=
  HalfTerminalFive.StageCap.digit_le_of_check (by decide) stageCap within

theorem stage_level_bound {j : ℕ} (within : j<19800) : layoutScore (stage j)≤7572 :=
  (layoutScore_mono (stage_bound within)).trans (by decide)

theorem archived_stage_eligible (i : Fin 327) {j : ℕ} (within : j<19800) :
    archiveScore (stage j)≤7572 ∧ archiveScore (stage j)≤tailScore i j := by
  rw [archiveScore_eq_layout ((stage_bound within).trans_lt (by decide))]
  exact ⟨stage_level_bound within,(stage_level_bound within).trans (by unfold tailScore; omega)⟩

#print axioms archiveScore_eq_layout
#print axioms archived_stage_eligible

end OppermannP2.HalfTerminalQuadratic.BridgeTail
