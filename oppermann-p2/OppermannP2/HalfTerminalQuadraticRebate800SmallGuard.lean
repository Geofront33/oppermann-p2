import OppermannP2.HalfTerminalQuadraticFeeGuardMass
import OppermannP2.HalfTerminalQuadraticRebate800SharedReads

/-! A uniform fee guard charged at three times its value on the finite bridge. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800SharedReads

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open Rebate800Budget (rowLo rowHi trimAt row_bounds row_cover square square_bound)
open Rebate800Schedule (count State level recordedStage)
open Cutpoints (edge)
open private physical_bucket score_members from OppermannP2.HalfTerminalQuadraticRowCost

set_option Elab.async false
set_option maxRecDepth 45000

theorem guard_row_bounds : ∀ i : Fin 544,29108≤trimAt i ∧ trimAt i≤30896 := by decide +kernel

theorem holdsAt_of_fee_room_three {n guard : ℕ} (band : InFiniteScore 29504 31296 n)
    (fees : Fin 544 → ℕ → ℕ) (charge : Fin 544 → ℕ)
    (budget : ∀ i, centeredMarkingWord (trimAt i) (fees i) ≤ charge i)
    (room : ∀ i, charge i+guard*3+square i < grossWord (baseWord (rowLo i)) (rowHi i) (trimAt i))
    (read : ∀ i, InFiniteScore (rowLo i) (rowHi i) n → ∀ A, A=n^2 ∨ A=n*(n+1) →
      ∀ k, 1600 ≤ k → k < trimAt i →
        ∃ slot offset words,slot ≤ count ∧ level (recordedStage slot) ≤ k ∧ offset ≤ 512 ∧
          State n A (rowLo i) slot words ∧
          rawOffer words (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤
            (trimAt i*(fees i k+guard):ℕ)) : HoldsAt n := by
  obtain ⟨i,inRow⟩ := row_cover band
  obtain ⟨lower,order,upper,span⟩ := row_bounds i
  obtain ⟨minTrim,maxTrim⟩ := guard_row_bounds i
  apply holdsAt_of_terminal_mark_with_square_trim (trim:=400) lower order (by omega) (by decide) inRow
    (fun large => square_bound i large inRow) _ (room i)
  intro A side
  have total := centered_fee_total_with_guard_three (guard:=guard) (by omega : 3200≤trimAt i) maxTrim (fees i) (budget i)
  apply marked_readout_of_fee_total (fun k => fees i k+guard) total
    (fun m hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1)
  intro p prime rough last
  have bucket : p ∈ MarkBuckets.bucket 1600 (trimAt i) := by
    rw [←physical_bucket]
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr last,prime⟩,rough⟩
  obtain ⟨slot,offset,words,cycle,before,off,physical,offer⟩ := read i inRow A side (smallScore p)
    (score_members.mp bucket).2.1 ((BuchstabTwoCut.score_lt_edge prime).mpr last)
  exact Rebate800Schedule.quote lower order upper span prime rough last cycle before off physical offer

#print axioms guard_row_bounds
#print axioms holdsAt_of_fee_room_three

end OppermannP2.HalfTerminalQuadratic.Rebate800SharedReads
