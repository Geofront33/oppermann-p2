import OppermannP2.HalfTerminalFivePackedRun

/-! Read a checkpoint again without repeating its physical recurrence. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2.FiniteSieve.Packed (Pair)

def CheckpointSound (stage : ℕ) (pack : PackedState) : Prop :=
  ∀ {n A lo}, InitialHardSound n A lo → (physicalPrefix stage pack).Sound n A lo

theorem CheckpointSound.seed {pack : PackedState} (checked : startPacked = some pack) :
    CheckpointSound 0 pack :=
  fun hard => startPacked_sound_of_hard hard checked

theorem CheckpointSound.advance {start finish : PackedState} {first len : ℕ} {origin : Pair}
    {observe : Observe} (previous : CheckpointSound first start) (base : origin = initialHard)
    (checked : runPackedFrom origin observe first len start = some finish) :
    CheckpointSound (first+len) finish := by
  rw [base] at checked
  intro n A lo hard
  exact (runPacked_sound_of_hard hard (previous hard) checked).1

#print axioms CheckpointSound.advance

end OppermannP2.HalfTerminalFive
