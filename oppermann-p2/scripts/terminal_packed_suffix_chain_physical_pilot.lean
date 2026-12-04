import TerminalPackedPilot.PrunedThird
import TerminalPackedPilot.PhysicalThird

namespace OppermannPackedStagePilot

open Finset OppermannP2 OppermannP2.HalfTerminalQuadratic LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint.Packed (view)
open LegendreP2.FiniteSieve.SimdWords (mix mix_get)

set_option Elab.async false
set_option maxRecDepth 30000

private noncomputable def suffixModel (n A lo : ℕ) (w : ℕ → ℝ) : PackedChain.Model :=
  ⟨n,A,lo,(5793:ℕ).primesBelow,w,HardReplay.cachedPages.table⟩

private theorem localCoordinate (i : ℕ) (fit : i ≤ 10388) :
    view (mix 10389 coordinate 0) i=i := by
  unfold view
  rw [mix_get,ite_eq_left (show i < 10389 by omega)]
  exact coordinates i (by omega)

theorem linked_suffix_physical {n A lo hi : ℕ} {w : ℕ → ℝ}
    (large : 2^60 ≤ n) (fit : lo ≤ 33536) (row : InFiniteScore lo hi n)
    (old : ∀ p ∈ bucket 1600 1602, w p=(658:ℝ))
    (fresh : ∀ p ∈ bucket 1602 1604, w p=(660:ℝ))
    (later : ∀ p ∈ bucket 1604 1606, w p=(662:ℝ)) :
    PackedChain.Suffix.SoundTrace 6635 (suffixModel n A lo w) suffixFirstCursor (bucket 1600 1602)
      [suffixNextEntry,suffixLastEntry] := by
  have prior1602 : (5793:ℕ).primesBelow∪bucket 1600 1602=Greaves.First.prior 1602 := by
    rw [←HardReplay.cutoff_eq,Greaves.First.prior_union (by decide : 1600 ≤ 1602)]
  have prior1604 : (5793:ℕ).primesBelow∪(bucket 1600 1602∪bucket 1602 1604)=Greaves.First.prior 1604 := by
    rw [←union_assoc,prior1602,Greaves.First.prior_union (by decide : 1602 ≤ 1604)]
  have inputs : PackedChain.Inputs (suffixModel n A lo w) suffixFirstCursor (bucket 1600 1602)
      [suffixNextEntry,suffixLastEntry] := by
    refine ⟨⟨EvenPilot.secondGroup_cert,by decide,?_,by decide,by decide,?_,by decide,?_⟩,
      ⟨third_cert,by decide,?_,by decide,by decide,?_,by decide,?_⟩,trivial⟩
    · change Disjoint ((5793:ℕ).primesBelow∪bucket 1600 1602) (bucket 1602 1604)
      rw [prior1602]
      exact Greaves.First.bucket_disjoint.symm
    · exact fun _ => by simpa only [suffixNextEntry,EvenPilot.secondGroup,freezeGroup] using second_card
    · intro p member
      exact fresh p member
    · change Disjoint ((5793:ℕ).primesBelow∪(bucket 1600 1602∪bucket 1602 1604)) (bucket 1604 1606)
      rw [prior1604]
      exact Greaves.First.bucket_disjoint.symm
    · exact fun _ => by simpa only [suffixLastEntry,thirdGroup,freezeGroup] using third_card
    · intro p member
      exact later p member
  have baseBound {d s} (cell : TerminalCell lo ((5793:ℕ).primesBelow) d s) :
      HalfJoint.hardMass Grid.Q n A d ((5793:ℕ).primesBelow) ≤ HardReplay.cachedPages.table.pos s :=
    (HardReplay.cached_hard HardReplay.pages_checked large fit row cell).1
  have weights (p : ℕ) (member : p ∈ bucket 1600 1602) : 0 ≤ w p ∧ w p ≤ (658:ℕ) := by
    rw [old p member]
    norm_num
  have start := PackedStage.suffix_sound_of_lattice (offset:=6635)
    (seed_sound (A:=A) large fit row old) weights (@baseBound)
  have primes : ∀ p ∈ (5793:ℕ).primesBelow∪bucket 1600 1602,p.Prime := by
    rw [prior1602]
    exact fun _ hp => (Nat.mem_primesBelow.mp hp).2
  exact PackedChain.Suffix.sound_of_checked (by decide) (by decide) localCoordinate
    (suffixPair_agrees base_agrees) (@baseBound) start primes weights inputs pruned_through1606

#print axioms linked_suffix_physical

end OppermannPackedStagePilot
