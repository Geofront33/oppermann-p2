import CoupledRows

/-! The physical stopping condition gives one interval of prime scores
for each retained stage, with a common upper endpoint across rows. -/

namespace OppermannP2.CoupledSingleton.Route

open HalfTerminalQuadratic Shared HalfJoint

def stopAddress (level : ℕ) : ℕ := 32*((33938-level)/32)

theorem stop_at_round {level s : ℕ} (low : 800≤level) (high : level≤33938) :
    ((level-800:ℕ):ℤ)≤anchor center (round32 s) ↔ s ≤ stopAddress level := by
  unfold anchor center round32 terminalHigh stopAddress
  push_cast [Nat.cast_sub low]
  omega

theorem stop_at_score_with_geometry {b : Budget} (ready : RowGeometry b) {level k : ℕ}
    (low : 800≤level) (high : level≤33938) :
    (level≤k ∧ 2*level+(b.hi-400)≤2*b.hi ∧
      ((level-800:ℕ):ℤ)≤anchor center (round32 (physicalAddress b k))) ↔
      (2*level≤b.hi+400 ∧ level≤k ∧ 33538+k≤b.lo+stopAddress level) := by
  rw [stop_at_round low high]
  unfold physicalAddress feeAddress
  have lower := ready.1
  have ordered := ready.2.1
  have upper := ready.2.2.2
  omega

theorem stop_at_score {b : Budget} (ready : Restart.ready b) {level k : ℕ}
    (low : 800≤level) (high : level≤33938) :
    (level≤k ∧ 2*level+(b.hi-400)≤2*b.hi ∧
      ((level-800:ℕ):ℤ)≤anchor center (round32 (physicalAddress b k))) ↔
      (2*level≤b.hi+400 ∧ level≤k ∧ 33538+k≤b.lo+stopAddress level) :=
  stop_at_score_with_geometry (ready_geometry ready) low high

#print axioms stop_at_score

end OppermannP2.CoupledSingleton.Route
