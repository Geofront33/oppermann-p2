import OppermannP2.HalfTerminalQuadraticTruncation
import OppermannP2.HalfTerminalQuadraticUpdate

/-! The marked fallback and adjacent residual prices of the terminal update. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear)

def fallbackAt (base updated : Table) (s m weight : ℕ) (up : Bool) : ℤ :=
  let a := channelResidual s m
  if up then (weight:ℤ)*base.pos s+linear (a-weight) (updated.pos s) (updated.neg s)
  else linear (-a) (updated.pos s) (updated.neg s)

theorem fallbackAt_sound {Q n A d s m weight : ℕ} {up : Bool}
    {base P : Finset ℕ} (w : ℕ→ℝ) (baseWords hard : Table)
    (weights : ∀ p∈P,0≤w p ∧ w p≤weight)
    (baseMass : hardMass Q n A d base ≤ baseWords.pos s)
    (positive : hardMass Q n A d (base∪P) ≤ hard.pos s)
    (negative : -hardMass Q n A d (base∪P) ≤ hard.neg s) :
    signed Q n A d (jointWeight n A base P w (channelResidual s m)) up ≤
      fallbackAt baseWords hard s m weight up := by
  have cap : ∀ p∈P,0≤w p ∧ w p≤((weight:ℤ):ℝ) := by simpa only [Int.cast_natCast] using weights
  have pair := marked_fallback_words (a:=channelResidual s m) w
    (show (0:ℤ) ≤ weight by positivity) cap baseMass positive negative
  cases up
  · exact pair.2
  · exact pair.1

def neighborAt (hard : Table) (s : ℕ) (earlier : ℤ) (up : Bool) : ℤ :=
  earlier+linear (if up then 944 else -944) (hard.pos s) (hard.neg s)

private theorem next_residual (s m : ℕ) : channelResidual s (m+1)=channelResidual s m+944 := by
  unfold channelResidual
  push_cast
  ring

theorem neighborAt_sound {Q n A d s m : ℕ} {up : Bool} {base P : Finset ℕ}
    (w : ℕ→ℝ) (hard : Table) (earlier : ℤ)
    (bound : signed Q n A d (jointWeight n A base P w (channelResidual s m)) up ≤ earlier)
    (positive : hardMass Q n A d (base∪P) ≤ hard.pos s)
    (negative : -hardMass Q n A d (base∪P) ≤ hard.neg s) :
    signed Q n A d (jointWeight n A base P w (channelResidual s (m+1))) up ≤
      neighborAt hard s earlier up := by
  have moved := signed_at_translated_word (target:=channelResidual s (m+1)) w up bound positive negative
  have shift : channelResidual s m+944-channelResidual s m=944 := by ring
  rw [next_residual,shift] at moved
  simpa only [neighborAt,next_residual] using moved

#print axioms fallbackAt_sound
#print axioms neighborAt_sound

end OppermannP2.HalfTerminalQuadratic
