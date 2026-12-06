import OppermannP2.HalfTerminalFivePackedRun
import OppermannP2.HalfTerminalFiveObservation

/-! Join independently replayed blocks of physical states and debit ceilings. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)

def ObservedBlock (n A lo : ℕ) (limits : ℕ → Limits) (first past : ℕ) : Prop :=
  ∀ i, first ≤ i → i < past →
    ∃ pack, (physicalPrefix i pack).Sound n A lo ∧ (limits i).check pack=true

theorem ObservedBlock.append {n A lo first mid past : ℕ} {limits : ℕ → Limits}
    (early : ObservedBlock n A lo limits first mid) (late : ObservedBlock n A lo limits mid past) :
    ObservedBlock n A lo limits first past := by
  intro i firstBound lastBound
  by_cases earlier : i < mid
  · exact early i firstBound earlier
  · exact late i (le_of_not_gt earlier) lastBound

theorem checkedBlock_sound_of_hard {n A lo first length : ℕ} {start finish : PackedState}
    {origin : Pair} {observe : Observe} {limits : ℕ → Limits}
    (hard : InitialHardSound n A lo)
    (origin_eq : origin=initialHard) (startValid : (physicalPrefix first start).Sound n A lo)
    (replay : runPackedFrom origin observe first length start=some finish)
    (cap_eq : ∀ i, first ≤ i → i < first+length → observe i=(limits i).check) :
    (physicalPrefix (first+length) finish).Sound n A lo ∧
      ObservedBlock n A lo limits first (first+length) := by
  rw [origin_eq] at replay
  obtain ⟨last,interior⟩ := runPacked_sound_of_hard hard startValid replay
  refine ⟨last,?_⟩
  intro i lower upper
  obtain ⟨pack,checked,valid⟩ := interior i lower upper
  exact ⟨pack,valid,cap_eq i lower upper ▸ checked⟩

theorem checkedBlock_sound {n A lo hi first length : ℕ} {start finish : PackedState}
    {origin : Pair} {observe : Observe} {limits : ℕ → Limits}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (origin_eq : origin=initialHard) (startValid : (physicalPrefix first start).Sound n A lo)
    (replay : runPackedFrom origin observe first length start=some finish)
    (cap_eq : ∀ i, first ≤ i → i < first+length → observe i=(limits i).check) :
    (physicalPrefix (first+length) finish).Sound n A lo ∧
      ObservedBlock n A lo limits first (first+length) :=
  checkedBlock_sound_of_hard (half_window_hard large fit band) origin_eq startValid replay cap_eq

theorem ObservedBlock.includeLast {n A lo first last : ℕ} {pack : PackedState} {limits : ℕ → Limits}
    (earlier : ObservedBlock n A lo limits first last)
    (valid : (physicalPrefix last pack).Sound n A lo) (checked : (limits last).check pack=true) :
    ∀ i, first ≤ i → i≤last → ∃ s, (physicalPrefix i s).Sound n A lo ∧ (limits i).check s=true := by
  intro i low high
  rcases lt_or_eq_of_le high with earlierIndex|rfl
  · exact earlier i low earlierIndex
  · exact ⟨pack,valid,checked⟩

#print axioms checkedBlock_sound
#print axioms ObservedBlock.append
#print axioms ObservedBlock.includeLast

end OppermannP2.HalfTerminalFive
