import OppermannP2.HalfTerminalFivePackedCompute
import OppermannP2.HalfTerminalFiveHard
import OppermannP2.Analytic.ReciprocalVerifiedCore

/-! Replay packed checkpoints from the actual initial hard sieve. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Joint.Packed (view)
open LegendreP2.Joint.Terminal.Machine (coords coords_get)
open HalfTerminalQuadratic (terminalHigh TerminalCell)
open HalfTerminalQuadratic.HardReplay
open Program (count)

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def initialHard : Pair := Through1664.output

private theorem coordinate_get (s : ℕ) (fits : s ≤ terminalHigh) : view coords s=s :=
  coords_get (fits.trans_lt (by decide))

noncomputable def startPacked : Option PackedState :=
  PackedState.seed (Simd.Cache.make count) coords initialHard

noncomputable def stepPacked := stepPackedFrom initialHard

noncomputable def runPacked := runPackedFrom initialHard

theorem startPacked_base {s : PackedState} (checked : startPacked=some s) :
    s.hard=initialHard := by
  simp only [startPacked,PackedState.seed,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at checked
  obtain ⟨_,_,_,_,_,_,rfl⟩ := checked
  rfl

/-- The packed replay only reads the hard state, so its physical scope is
the scope of that state. -/
abbrev InitialHardSound (n A lo : ℕ) : Prop :=
  HalfTerminalQuadratic.HardReplay.Sound n A lo ((8192:ℕ).primesBelow) initialHard

theorem initialHard_sound_shifted {n A lo hi : ℕ} (large : 511 ≤ n)
    (positive : 1 ≤ lo) (fit : lo-1 ≤ 33536) (band : InFiniteScore lo hi n) :
    InitialHardSound n A (lo-1) :=
  half_window_hard_of_width_score fit
    (by simpa only [halfRadius] using half_length_score large positive band.1)

theorem startPacked_sound_of_hard {n A lo : ℕ} {s : PackedState}
    (hard : InitialHardSound n A lo)
    (checked : startPacked=some s) : (physicalPrefix 0 s).Sound n A lo := by
  apply packed_seed_sound coordinate_get _ checked
  intro d x cell
  simpa only [Simd.wordTable,Simd.words,Int.cast_neg] using hard cell

theorem startPacked_sound {n A lo hi : ℕ} {s : PackedState}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (checked : startPacked=some s) : (physicalPrefix 0 s).Sound n A lo :=
  startPacked_sound_of_hard (half_window_hard large fit band) checked

theorem stepPacked_sound_of_hard {n A lo a : ℕ} {start finish : PackedState}
    (hard : InitialHardSound n A lo)
    (starts : (physicalPrefix a start).Sound n A lo)
    (checked : stepPacked a start=some finish) : (physicalPrefix (a+1) finish).Sound n A lo := by
  apply packed_advance_sound coordinate_get OppermannP2.verified_joint_mass_edge _ starts checked
  intro d x cell
  simpa only [Simd.wordTable,Simd.words] using (hard cell).1

theorem stepPacked_sound {n A lo hi a : ℕ} {start finish : PackedState}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (starts : (physicalPrefix a start).Sound n A lo)
    (checked : stepPacked a start=some finish) : (physicalPrefix (a+1) finish).Sound n A lo :=
  stepPacked_sound_of_hard (half_window_hard large fit band) starts checked

theorem runPacked_sound_of_hard {n A lo a len : ℕ} {start finish : PackedState} {observe : Observe}
    (hard : InitialHardSound n A lo)
    (startValid : (physicalPrefix a start).Sound n A lo)
    (checked : runPacked observe a len start=some finish) :
    (physicalPrefix (a+len) finish).Sound n A lo ∧
      ∀ i, a ≤ i → i<a+len → ∃ s, observe i s=true ∧ (physicalPrefix i s).Sound n A lo := by
  induction len generalizing a start with
  | zero =>
    obtain rfl := Option.some.inj checked
    exact ⟨startValid,by intro i lo hi; omega⟩
  | succ k ih =>
    rw [runPacked,runPackedFrom] at checked
    split at checked
    · rename_i observed
      obtain ⟨next,stepChecked,tail⟩ := Option.bind_eq_some_iff.mp checked
      have nextValid := stepPacked_sound_of_hard hard startValid stepChecked
      obtain ⟨last,remaining⟩ := ih nextValid tail
      have add : a+1+k=a+(k+1) := by omega
      rw [add] at last remaining
      refine ⟨last,?_⟩
      intro i lower upper
      rcases Nat.eq_or_lt_of_le lower with rfl|later
      · exact ⟨start,observed,startValid⟩
      · exact remaining i (by omega) upper
    · contradiction

theorem runPacked_sound {n A lo hi a len : ℕ} {start finish : PackedState} {observe : Observe}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (startValid : (physicalPrefix a start).Sound n A lo)
    (checked : runPacked observe a len start=some finish) :
    (physicalPrefix (a+len) finish).Sound n A lo ∧
      ∀ i, a ≤ i → i<a+len → ∃ s, observe i s=true ∧ (physicalPrefix i s).Sound n A lo :=
  runPacked_sound_of_hard (half_window_hard large fit band) startValid checked

theorem runPacked_inclusive {n A lo hi a len : ℕ} {start finish : PackedState} {observe : Observe}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n)
    (startValid : (physicalPrefix a start).Sound n A lo)
    (checked : runPacked observe a len start=some finish)
    (lastSeen : observe (a+len) finish=true) :
    ∀ i, a ≤ i → i ≤ a+len → ∃ s, observe i s=true ∧ (physicalPrefix i s).Sound n A lo := by
  obtain ⟨last,interior⟩ := runPacked_sound large fit band startValid checked
  intro i lower upper
  rcases lt_or_eq_of_le upper with earlier|rfl
  · exact interior i lower earlier
  · exact ⟨finish,lastSeen,last⟩

#print axioms startPacked_sound
#print axioms initialHard_sound_shifted
#print axioms runPacked_sound_of_hard
#print axioms stepPacked_sound
#print axioms runPacked_sound
#print axioms runPacked_inclusive

end OppermannP2.HalfTerminalFive
