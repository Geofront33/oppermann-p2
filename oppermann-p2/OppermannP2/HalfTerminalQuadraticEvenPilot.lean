import OppermannP2.HalfTerminalQuadraticCoefficients
import OppermannP2.HalfTerminalQuadraticHardPagesData

/-! The first actual two-score groups of the even-address terminal replay. -/

namespace OppermannP2.HalfTerminalQuadratic.EvenPilot

open Finset LegendreP2 LegendreP2.FiniteSieve
open Greaves (GroupCertificate)
open LegendreP2.MarkBuckets (bucket)
open LegendreP2.Joint (hits)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def firstGroup : Group := freezeGroup 1602 9
  #[8796093022208,13583915888,9316260,3723,0,0,0,0,0,0]
  #[8796093022208,13583915889,9329077,3741,1,1,1,1,1,1]

def secondGroup : Group := freezeGroup 1604 8
  #[8796093022208,11974174750,7127698,2422,0,0,0,0,0]
  #[8796093022208,11974174751,7138927,2436,1,1,1,1,1]

theorem firstGroup_cert : GroupCertificate Grid.Q terminalHigh (bucket 1600 1602) firstGroup 1 := by
  apply freezeGroup_cert (source:=(Greaves.First.cell 1600 1602).group)
  · exact Greaves.First.cell_certificate (by decide) (by decide)
  · decide +kernel

theorem secondGroup_cert : GroupCertificate Grid.Q terminalHigh (bucket 1602 1604) secondGroup 1 := by
  apply freezeGroup_cert (source:=(Greaves.First.cell 1602 1604).group)
  · exact Greaves.First.cell_certificate (by decide) (by decide)
  · decide +kernel

noncomputable def firstExpected : TerminalWords :=
  let initial := HardReplay.cachedPages.table
  (TerminalWords.seed initial).advanceLocal initial true Grid.Q 0 0 9 firstGroup

private theorem first_card : (bucket 1600 1602).card=9 := by
  have count : (Greaves.Bank.numbers 1600 1602).1=9 := by decide +kernel
  rwa [Greaves.Bank.numbers_eq (by decide)] at count

theorem firstExpected_sound {n A lo hi : ℕ} {w : ℕ→ℝ} (large : 2^60≤n) (fit : lo≤33536)
    (row : InFiniteScore lo hi n) (fresh : ∀ p ∈ bucket 1600 1602,w p=(658:ℝ)) :
    firstExpected.Sound Grid.Q n A lo 1602 false ((5793:ℕ).primesBelow) (bucket 1600 1602) w := by
  let base := (5793:ℕ).primesBelow
  let cached := HardReplay.cachedPages.table
  let initial := TerminalWords.seed cached
  have baseRead {d s : ℕ} (c : TerminalCell lo base d s) :
      HalfJoint.hardMass Grid.Q n A d base ≤ cached.pos s ∧
      -HalfJoint.hardMass Grid.Q n A d base ≤ cached.neg s :=
    HardReplay.cached_hard HardReplay.pages_checked large fit row c
  have safe : initial.Sound Grid.Q n A lo 0 true base ∅ w :=
    TerminalWords.seed_sound w cached (fun c=>baseRead c)
  have separated : Disjoint (base∪∅) (bucket 1600 1602) := by
    rw [union_empty,show base=(5793:ℕ).primesBelow from rfl,←HardReplay.cutoff_eq]
    exact Greaves.First.bucket_disjoint.symm
  have prime : ∀ p ∈ base∪∅, p.Prime := by
    simp only [union_empty,base]
    exact fun _ h=>(Nat.mem_primesBelow.mp h).2
  have count (m : ℕ) : (hits (bucket 1600 1602) m).card≤9 :=
    (card_le_card (filter_subset _ _)).trans_eq first_card
  have next := TerminalWords.advance_sound (M:=9) (g:=firstGroup) safe firstGroup_cert (by decide)
    (by decide) separated prime (by decide) (Or.inl rfl) (by decide)
    (fun _=>by simpa only [firstGroup,freezeGroup] using first_card)
    (previousWeight:=0) (by simp) (by decide)
    (fun p hp=>by simpa only [show firstGroup.score-944=658 by decide,Nat.cast_ofNat] using fresh p hp)
    (fun m _ => count m) cached (fun c=>(baseRead c).1)
  have localCheck := TerminalWords.advanceLocal_sound next
  simpa only [firstExpected,base,cached,initial,empty_union,show firstGroup.score=1602 from rfl] using localCheck

theorem firstStored_sound {n A lo hi : ℕ} {w : ℕ→ℝ} {stored : TerminalWords}
    (large : 2^60≤n) (fit : lo≤33536) (row : InFiniteScore lo hi n)
    (fresh : ∀ p ∈ bucket 1600 1602,w p=(658:ℝ))
    (checks : ∀ i : Fin 133,checkStrideWindow firstExpected stored false 1602 2 (128*i.val) 128=true) :
    (latticeFill HardReplay.cachedPages.table stored 2 658).Sound Grid.Q n A lo 1602 false
      ((5793:ℕ).primesBelow) (bucket 1600 1602) w := by
  apply (firstExpected_sound (A:=A) large fit row fresh).transfer_lattice
  · exact fun _ live even=>even_blocks_cover checks live even
  · intro p hp
    rw [fresh p hp]
    norm_num
  · exact fun c=>(HardReplay.cached_hard HardReplay.pages_checked large fit row c).1

theorem firstStored_prefix_sound {n A lo hi blocks : ℕ} {w : ℕ→ℝ} {stored : TerminalWords}
    (large : 2^60≤n) (fit : lo≤33536) (row : InFiniteScore lo hi n)
    (fresh : ∀ p ∈ bucket 1600 1602,w p=(658:ℝ))
    (checks : ∀ i : Fin blocks,checkStrideWindow firstExpected stored false 1602 2 (128*i.val) 128=true) :
    (selectedFill HardReplay.cachedPages.table stored (fun s=>s < 256*blocks ∧ 2∣s) 658).Sound
      Grid.Q n A lo 1602 false ((5793:ℕ).primesBelow) (bucket 1600 1602) w := by
  apply (firstExpected_sound (A:=A) large fit row fresh).transfer_selected
  · exact fun _ _ selected=>even_prefix_blocks_cover checks selected.1 selected.2
  · intro p hp
    rw [fresh p hp]
    norm_num
  · exact fun c=>(HardReplay.cached_hard HardReplay.pages_checked large fit row c).1

#print axioms firstGroup_cert
#print axioms secondGroup_cert
#print axioms firstExpected_sound
#print axioms firstStored_sound
#print axioms firstStored_prefix_sound

end OppermannP2.HalfTerminalQuadratic.EvenPilot
