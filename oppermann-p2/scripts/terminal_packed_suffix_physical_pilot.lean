import TerminalPackedPilot.Physical
import TerminalPackedPilot.SuffixSecond
import OppermannP2.HalfTerminalQuadraticPackedSuffixPhysical

namespace OppermannPackedStagePilot

open Finset OppermannP2 OppermannP2.HalfTerminalQuadratic LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint.Packed (view)
open LegendreP2.FiniteSieve.SimdWords (mix mix_get)

set_option Elab.async false
set_option maxRecDepth 30000
set_option exponentiation.threshold 50000

private theorem localCoordinates (i : ℕ) (fit : i ≤ 10388) :
    view (mix 10389 coordinate 0) i=i := by
  unfold view
  rw [mix_get,ite_eq_left (show i < 10389 by omega)]
  exact coordinates i (by omega)

theorem second_suffix_physical {n A lo hi : ℕ} {w : ℕ → ℝ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (row : InFiniteScore lo hi n)
    (old : ∀ p ∈ bucket 1600 1602,w p=(658:ℝ))
    (fresh : ∀ p ∈ bucket 1602 1604,w p=(660:ℝ)) :
    (second_suffix.fillFrom HardReplay.cachedPages.table 6635 660).Sound Grid.Q n A lo 1604 false
      ((5793:ℕ).primesBelow) (bucket 1600 1602 ∪ bucket 1602 1604) w := by
  have prior := seed_sound (A:=A) large fit row old
  have hardBound {d s} (cell : TerminalCell lo ((5793:ℕ).primesBelow) d s) :
      HalfJoint.hardMass Grid.Q n A d ((5793:ℕ).primesBelow) ≤ HardReplay.cachedPages.table.pos s :=
    (HardReplay.cached_hard HardReplay.pages_checked large fit row cell).1
  have capped (p : ℕ) (member : p ∈ bucket 1600 1602) : 0 ≤ w p ∧ w p ≤ (658:ℕ) := by
    rw [old p member]
    norm_num
  have cropped := PackedStage.suffix_sound_of_lattice (offset:=6635) prior capped (@hardBound)
  have priorPrimes : ((5793:ℕ).primesBelow)∪bucket 1600 1602=Greaves.First.prior 1602 := by
    rw [←HardReplay.cutoff_eq,Greaves.First.prior_union (by decide : 1600≤1602)]
  have separated : Disjoint (((5793:ℕ).primesBelow)∪bucket 1600 1602) (bucket 1602 1604) := by
    rw [priorPrimes]
    exact Greaves.First.bucket_disjoint.symm
  have prime : ∀ p∈((5793:ℕ).primesBelow)∪bucket 1600 1602,p.Prime := by
    rw [priorPrimes]
    exact fun _ h => (Nat.mem_primesBelow.mp h).2
  exact PackedStage.stepSuffix_sound (by decide) (by decide) (by decide) localCoordinates
    (suffixPair_agrees base_agrees) cropped EvenPilot.secondGroup_cert separated prime (by decide) (by decide)
    (fun _=>by simpa only [EvenPilot.secondGroup,freezeGroup] using second_card) capped (by decide)
    (fun p member => by
      simpa only [show EvenPilot.secondGroup.score-944=660 by decide,Nat.cast_ofNat] using fresh p member)
    (@hardBound) second_suffix_checked

#print axioms second_suffix_physical

end OppermannPackedStagePilot
