import TerminalPackedPilot.NativeSuffixPhysical
import QuadraticSuffixReplay.Batch6To17

/-! Apply the common physical induction to a batch of twelve checked native transitions. -/

namespace OppermannPackedStagePilot

open OppermannP2 OppermannP2.HalfTerminalQuadratic LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (view)
open LegendreP2.FiniteSieve.SimdWords (mix mix_get)
open QuadraticSuffixReplay.Batch6To17 (groups snapshots groups_checked steps_checked)

set_option Elab.async false
set_option maxRecDepth 40000

theorem native_physical_through1634 {n A lo hi : ℕ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (band : InFiniteScore lo hi n) :
    PackedChain.Suffix.SoundTrace 6635
      (GapSchedule.modelAt n A lo ((5793:ℕ).primesBelow) HardReplay.cachedPages.table)
      nativeCursor1610 markedAt1610 (GapSchedule.frozenEntriesFrom groups snapshots 5 12) := by
  have baseBound {d s} (cell : TerminalCell lo ((5793:ℕ).primesBelow) d s) :
      HalfJoint.hardMass Grid.Q n A d ((5793:ℕ).primesBelow) ≤ HardReplay.cachedPages.table.pos s :=
    (HardReplay.cached_hard HardReplay.pages_checked large fit band cell).1
  have coords (i : ℕ) (live : i ≤ 10388) : view (mix 10389 coordinate 0) i=i := by
    unfold view
    rw [mix_get,ite_eq_left (show i < 10389 by omega)]
    exact coordinates i (by omega)
  have primes : ∀ p ∈ ((5793:ℕ).primesBelow)∪markedAt1610,p.Prime := by
    rw [primeSetAt1610]
    exact fun _ hp => (Nat.mem_primesBelow.mp hp).2
  have inputs := GapSchedule.inputs_of_frozen_range (n:=n) (A:=A) (lower:=lo)
    (start:=5) (count:=12) (hard:=HardReplay.cachedPages.table) (old:=nativeCursor1610)
    (cache:=groups) (saved:=snapshots)
    (by decide) primeSetAt1610 (by decide) (by decide) groups_checked
  exact PackedChain.Suffix.sound_of_checked (offset:=6635) (half:=10388) (by decide) (by decide) coords
    (suffixPair_agrees base_agrees) (@baseBound) (native_at1610 large fit band) primes
    (fun _ member => weightsAt1610 member) inputs steps_checked

#print axioms native_physical_through1634

end OppermannPackedStagePilot
