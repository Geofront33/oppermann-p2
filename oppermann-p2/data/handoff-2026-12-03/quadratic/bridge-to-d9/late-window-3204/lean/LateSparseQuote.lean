import LateSparse
import OppermannP2.HalfTerminalQuadraticPackedZeroQuotes
import OppermannP2.HalfTerminalQuadraticPackedUnitSuffixQuotes

/-! Supply the actual late tail run from the sparse stage-3200 anchor. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail.LateSparseQuote3204

open LegendreP2
open CompressedSchedule (level priorAt markedAt weight recordedStage)
open PackedUnitReplay.LateSparse3204 (saved3200 saved3204 addresses3200 addresses3204 terminal_addresses
  conditional_sound)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def run : TailRun := ⟨2701,2713,3204⟩

theorem recorded_run : run∈tailRuns := by decide +kernel

private theorem checked_quotes : ∀ k : Fin 12,
    rawOffer saved3204 (13267+k.val) 4≤((raw (2701+k.val)+29036*feeGuard:ℕ):ℤ) := by decide +kernel

theorem conditional_tail_read {n A j : ℕ} {i : Fin 416} {old : TerminalWords}
    (prior : old.Sound Grid.Q n A (rowLo i) (level 3200) false (priorAt 0) (markedAt 3200) weight)
    (same : old.SameOn saved3200 (fun s => s∈addresses3200))
    (large : 2^60≤n) (band : InFiniteScore (rowLo i) (rowHi i) n)
    (half : A=n^2 ∨ A=n*(n+1)) (lower : run.lower≤j) (upper : j<run.upper) :
    ∃ actual : TerminalWords, StateForRead n i A run.stage actual ∧
      rawOffer actual (referenceAddress j 0) 4≤((raw j+29036*feeGuard:ℕ):ℤ) := by
  obtain ⟨left,right⟩ := row_fits i
  obtain ⟨actual,physical,agrees⟩ := conditional_sound prior same large left band right half
  have stage : recordedStage run.stage=3204 := by decide +kernel
  have nonzero : (3204:ℕ)≠0 := by decide
  change 2701≤j at lower
  change j<2713 at upper
  let k : Fin 12 := ⟨j-2701,by omega⟩
  have index : 2701+k.val=j := by
    change 2701+(j-2701)=j
    omega
  have first : 13267+k.val=referenceAddress j 0 := by
    unfold referenceAddress
    omega
  have inside : referenceAddress j 0∈addresses3204 := by
    rw [terminal_addresses,←first]
    exact List.mem_range'.mpr ⟨k.val,k.isLt,by rw [Nat.one_mul]⟩
  refine ⟨actual,?_,?_⟩
  · simpa only [StateForRead,stage,decide_eq_false nonzero] using physical
  · have quoted := checked_quotes k
    rw [first,index] at quoted
    simpa only [rawOffer,agrees.mark _ inside 0 true,agrees.pos _ inside] using quoted

#print axioms conditional_tail_read

end OppermannP2.HalfTerminalQuadratic.CompressedTail.LateSparseQuote3204
