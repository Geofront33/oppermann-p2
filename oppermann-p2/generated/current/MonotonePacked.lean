import CoupledActualStage
import CoupledStoppedReplay

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords Simd.Cache
open LegendreP2.Joint.Packed (view)
open HalfTerminalQuadratic Shared HardColumns
open HalfTerminalFive.RefinedImplicit (layoutGroup)
open CoupledSingleton Route

/-- The old positive bound applies on an initial segment of the lattice. -/
def retainPrefix (center cap : ℤ) : ℕ :=
  let limit := (center-cap).toNat
  if center < cap then 0
  else if terminalAddress ≤ limit then latticeLength
  else min regularCount (limit / 32 + 1)

theorem retainPrefix_exact {center cap : ℤ} {i : ℕ} (hi : i<latticeLength) :
    i < retainPrefix center cap ↔ cap ≤ anchor center (latticeAddress i) := by
  unfold retainPrefix latticeAddress anchor
  change i<1065 at hi
  change (i < (if center<cap then 0 else if 34047≤(center-cap).toNat then
    1065 else min 1064 ((center-cap).toNat/32+1))) ↔
    cap ≤ center - (↑(if i<1064 then 32*i else 34047):ℤ)
  by_cases nonempty : center<cap
  · rw [ite_eq_left nonempty]
    omega
  · rw [ite_eq_right nonempty]
    by_cases all : 34047≤(center-cap).toNat
    · rw [ite_eq_left all]
      split <;> omega
    · rw [ite_eq_right all]
      by_cases regular : i<1064
      · rw [ite_eq_left regular, Nat.lt_min]
        omega
      · rw [ite_eq_right regular, Nat.lt_min]
        omega

def packedRetain (length cutoff : ℕ) (prior next : Words) : Option Words := do
  let bound ← (make length).minimum prior.up next.up
  return ⟨blend cutoff bound next.up, next.neg⟩

theorem packedRetain_read {cutoff i length : ℕ} {prior next checked : Words}
    (h : packedRetain length cutoff prior next = some checked) (hi : i<length) :
    (view checked.up i = if i<cutoff then min (view prior.up i) (view next.up i)
                          else view next.up i) ∧ view checked.neg i = view next.neg i := by
  simp only [packedRetain, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨bound, proof, rfl⟩ := h
  exact ⟨by rw [blend_view, minimum_view proof hi], rfl⟩

/-- Intersecting the previous positive bound commutes with the retained
stage's comparison to the corresponding ordinary marks. -/
theorem retain_refines {center cap : ℤ} {computed : Frame} {oldHard newHard prior next checked : Words}
    {oldTel newTel : ℕ}
    (stage : Refines computed (frameOf newHard next newTel))
    (retained : packedRetain latticeLength (retainPrefix center cap) prior next = some checked) :
    Refines ((frameOf oldHard prior oldTel).retain computed center cap) (frameOf newHard checked newTel) := by
  refine ⟨stage.hard, stage.atCap, ?_⟩
  intro s live kept positive
  have index := (latticeAddress_round s).trans (round32_self kept live)
  have hi := roundedIndex_lt s
  have read := packedRetain_read (i:=roundedIndex s) retained hi
  have included := retainPrefix_exact (center:=center) (cap:=cap) hi
  rw [index] at included
  cases positive
  · change computed.mark.neg s ≤ view checked.neg (roundedIndex s)
    rw [read.2]
    exact stage.mark s live kept false
  · change (if cap ≤ anchor center s then min (view prior.up (roundedIndex s)) (computed.mark.pos s)
             else computed.mark.pos s) ≤ view checked.up (roundedIndex s)
    rw [read.1]
    have supplied : computed.mark.pos s ≤ view next.up (roundedIndex s) := stage.mark s live kept true
    by_cases accept : cap ≤ anchor center s
    · rw [ite_eq_left accept, ite_eq_left (included.mpr accept)]
      exact min_le_min_left _ supplied
    · rw [ite_eq_right accept, ite_eq_right (mt included.mp accept)]
      exact supplied

def stoppedStep (stage : ℕ) (control : StepInput) (prior : Words) : Option Words := do
  let next ← step latticeLength (make latticeLength) control prior
  packedRetain latticeLength (retainPrefix center (Route.cap (stage+1))) prior next

theorem actual_stopped_stage_refines {stage tel nextTel increase : ℕ}
    {ordinary nextOrdinary : FiniteSieve.Packed.Pair} {mark after : Words} {control : StepInput}
    (hardChecked : HardColumns.update (128+stage) ordinary = some nextOrdinary)
    (gap : (increase:ℤ) = Route.cap (stage+1)-Route.cap stage)
    (carryChecked : capStep (terminalHigh+1) (make (terminalHigh+1)) tel increase ordinary.a = some nextTel)
    (coefficients : ∀ i < latticeLength,
      ValidCoefficients control i center (Route.cap stage) (Route.cap (stage+1)) (layoutGroup (128+stage)))
    (markedChecked : stoppedStep stage
      (actualInput (layoutGroup (128+stage)) tel nextTel (hardWords ordinary) (hardWords nextOrdinary) control)
      mark = some after) :
    Refines (Route.stoppedStep stage (frameOf (hardWords ordinary) mark tel))
      (frameOf (hardWords nextOrdinary) after nextTel) := by
  simp only [stoppedStep, bind, Option.bind_eq_some_iff] at markedChecked
  obtain ⟨unretained, stepGood, retainGood⟩ := markedChecked
  exact retain_refines (actual_stage_refines hardChecked gap carryChecked coefficients stepGood) retainGood

#print axioms retainPrefix_exact
#print axioms packedRetain_read
#print axioms actual_stopped_stage_refines

end OppermannP2.CoupledLattice.Packed
