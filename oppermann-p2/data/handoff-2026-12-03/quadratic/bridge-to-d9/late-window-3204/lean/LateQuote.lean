import LateWindow
import OppermannP2.HalfTerminalQuadraticPackedUnitLocalHead1605

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail.LateQuote3204

open LegendreP2
open CompressedSchedule (level priorAt markedAt weight recordedStage)
open PackedUnitReplay.LateWindowBenchmark (anchor endpoint conditional_sound)
open PackedUnitSuffixSound (readSuffix)
open private lift from OppermannP2.HalfTerminalQuadraticPackedUnitConstructSuffix

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def run : TailRun := ⟨2701,2713,3204⟩

theorem recorded_run : run ∈ tailRuns := by decide +kernel

private theorem quoteChecked : checkTailWindow (lift 13267 endpoint) run=some true :=
  checkPackedUnit% "late shared tail at stage 3204" (some true)

theorem conditional_tail_read {n A j : ℕ} {i : Fin 416} {old : TerminalWords}
    (prior : old.Sound Grid.Q n A (rowLo i) (level 3200) false (priorAt 0) (markedAt 3200) weight)
    (same : old.SameWindow (readSuffix 13267 anchor) 13267 34048)
    (large : 2^60 ≤ n) (band : InFiniteScore (rowLo i) (rowHi i) n)
    (half : A=n^2 ∨ A=n*(n+1)) (lower : run.lower ≤ j) (upper : j < run.upper) :
    ∃ actual : TerminalWords, StateForRead n i A run.stage actual ∧
      rawOffer actual (referenceAddress j 0) 4 ≤ ((raw j+29036*feeGuard:ℕ):ℤ) := by
  obtain ⟨left,right⟩ := row_fits i
  obtain ⟨actual,physical,agrees⟩ := conditional_sound prior same large left band right half
  have stage : recordedStage run.stage=3204 := by decide +kernel
  have nonzero : (3204:ℕ)≠0 := by decide
  have before : 13267 ≤ referenceAddress j 0 := by
    change 2701 ≤ j at lower
    unfold referenceAddress
    omega
  have inside : referenceAddress j 0 < 13279 := by
    change j < 2713 at upper
    unfold referenceAddress
    omega
  refine ⟨actual,?_,?_⟩
  · simpa only [StateForRead,stage,decide_eq_false nonzero] using physical
  · rw [read_of_window agrees before inside]
    exact checkTailWindow_sound quoteChecked lower upper

#print axioms conditional_tail_read

end OppermannP2.HalfTerminalQuadratic.CompressedTail.LateQuote3204
