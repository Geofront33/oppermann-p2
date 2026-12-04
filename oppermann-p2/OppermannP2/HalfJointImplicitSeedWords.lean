import OppermannP2.HalfJointImplicitSeed
import LegendreP2.JointImplicitWheelHardSound

/-! Read the implicit master seed from the checked period-2310 packed
prefix. The score-1920 cutoff is already a checkpoint in that prefix. -/

namespace OppermannP2.HalfJoint.ImplicitSeed

open LegendreP2 FiniteSieve Simd
open Greaves (slice strideTable)
open Greaves.First (cell)
open Greaves.JointWheel (baseTable)
open Greaves.JointImplicitWheel (initial_eq)
open Greaves.Wheel.Full.PackedSeed (rowSeed extended_agrees)
open Greaves.SoftRows (hardAdvance stages_agree hardAdvance_join)
open private upto368 upto416 from LegendreP2.JointImplicitWheelHardSound

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 100000

private theorem groups (N : ℕ) : Greaves.JointWheel.hardGroups N = HalfJoint.hardGroups N := by
  unfold Greaves.JointWheel.hardGroups HalfJoint.hardGroups Greaves.First.hardSegment
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  change (cell (256+4*(48+j)) (260+4*(48+j))).group = (cell (448+4*j) (452+4*j)).group
  rw [show 256+4*(48+j)=448+4*j by omega, show 260+4*(48+j)=452+4*j by omega]

private theorem agree {bits : ℕ} {word : Packed.Pair}
    (transition : hardAdvance 3564 48 (32*bits-112) Greaves.JointImplicitWheel.initial=some word) :
    Agrees words 7659 (strideTable 4 (masterSeed 30000 bits)) word := by
  have ok (g : Group) (hg : g∈Greaves.JointWheel.hardGroups (32*bits-112)) : 0<g.score ∧ 4∣g.score := by
    rw [groups] at hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    change 0<452+4*j ∧ 4∣452+4*j
    omega
  have base : Greaves.First.projection 0 (rowSeed 30000)=strideTable 4 (rowSeed 30000) := by
    simp [Greaves.First.projection,slice,strideTable]
  have init := Eq.mpr (congrArg (fun t=>Agrees words (Greaves.SoftRows.bound 3564)
    t Greaves.JointImplicitWheel.initial) base)
    (initial_eq ▸ extended_agrees 3564)
  have result := stages_agree 3564 (l:=0) (Nat.zero_le _)
    (Greaves.JointWheel.hardGroups (32*bits-112)) ok init transition
  have projected (t : Table) : Greaves.First.projection 0 t=strideTable 4 t := by
    simp [Greaves.First.projection,slice,strideTable]
  rw [projected] at result
  change Agrees words 7659 (strideTable 4 (baseTable 30000 (32*bits-112))) word at result
  unfold baseTable at result
  unfold masterSeed
  rw [groups] at result
  exact result

theorem packed_fifteen : Agrees words 7659 (strideTable 4 (masterSeed 30000 15))
    Greaves.JointImplicitWheel.Hard5.output := agree upto416

theorem packed_fourteen_of {word : Packed.Pair}
    (checked : hardAdvance 3564 368 16 Greaves.JointImplicitWheel.Hard4.output=some word) :
    Agrees words 7659 (strideTable 4 (masterSeed 30000 14)) word :=
  agree (@hardAdvance_join 3564 48 320 16 Greaves.JointImplicitWheel.initial
    Greaves.JointImplicitWheel.Hard4.output word
    upto368 checked)

#print axioms packed_fifteen
#print axioms packed_fourteen_of

end OppermannP2.HalfJoint.ImplicitSeed
