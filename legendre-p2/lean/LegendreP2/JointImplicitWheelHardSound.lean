module

public import LegendreP2.JointImplicitWheelHard6
public import LegendreP2.JointWheelHardSound
public import LegendreP2.JointHardSound

@[expose] public section

namespace LegendreP2.Greaves.JointImplicitWheel
open Finset FiniteSieve MarkBuckets Cutpoints Simd
open First (hardSegment Descriptor)
open SoftRows (hardAdvance stages_agree)
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

private theorem upto112 : hardAdvance 3564 48 64 initial=some Hard0.output :=
  Hard0.transition

private theorem upto176 : hardAdvance 3564 48 128 initial=some Hard1.output :=
  @SoftRows.hardAdvance_join 3564 48 64 64 initial Hard0.output Hard1.output upto112 Hard1.transition

private theorem upto240 : hardAdvance 3564 48 192 initial=some Hard2.output :=
  @SoftRows.hardAdvance_join 3564 48 128 64 initial Hard1.output Hard2.output upto176 Hard2.transition

private theorem upto304 : hardAdvance 3564 48 256 initial=some Hard3.output :=
  @SoftRows.hardAdvance_join 3564 48 192 64 initial Hard2.output Hard3.output upto240 Hard3.transition

private theorem upto368 : hardAdvance 3564 48 320 initial=some Hard4.output :=
  @SoftRows.hardAdvance_join 3564 48 256 64 initial Hard3.output Hard4.output upto304 Hard4.transition

private theorem upto416 : hardAdvance 3564 48 368 initial=some Hard5.output :=
  @SoftRows.hardAdvance_join 3564 48 320 48 initial Hard4.output Hard5.output upto368 Hard5.transition

private theorem upto448 : hardAdvance 3564 48 400 initial=some Hard6.output :=
  @SoftRows.hardAdvance_join 3564 48 368 32 initial Hard5.output Hard6.output upto416 Hard6.transition

open JointWheel (hardGroups baseTable)

theorem hard_agree :
    Agrees words 7659 (strideTable 4 (baseTable 30000 400)) Hard6.output := by
  have ok (g : Group) (hg : g∈hardGroups 400) : 0<g.score ∧ 4∣g.score := by
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hg
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hd
    change 0<260+4*(48+j) ∧ 4∣260+4*(48+j);omega
  have base : First.projection 0 (Wheel.Full.PackedSeed.rowSeed 30000)=strideTable 4 (Wheel.Full.PackedSeed.rowSeed 30000) := by
    simp [First.projection,slice,strideTable]
  have init := Eq.mpr (congrArg (fun s=>Agrees words (SoftRows.bound 3564) s (initial)) base)
    (initial_eq ▸ Wheel.Full.PackedSeed.extended_agrees 3564)
  have result := stages_agree 3564 (l:=0) (Nat.zero_le _) (hardGroups 400) ok init upto448
  have proj (t : Table) : First.projection 0 t=strideTable 4 t := by simp [First.projection,slice,strideTable]
  rw [proj] at result
  exact result

theorem hard_slice {l : ℕ} (hi : l≤30000) (N : ℕ) :
    baseTable l N=slice (baseTable 30000 N) (30000-l) := by
  let d:=30000-l
  have cells (s : ℕ) : ((d+s:ℕ):ℤ)-(30000+127:ℕ)=(s:ℤ)-(l+127:ℕ) := by
    dsimp only [d];push_cast;omega
  have seed : Wheel.Full.PackedSeed.rowSeed l=slice (Wheel.Full.PackedSeed.rowSeed 30000) d := by
    apply congrArg₂ Table.mk <;> funext s <;> simp only [Wheel.Full.PackedSeed.rowSeed,slice,Wheel.Full.seed,cells]
  have sh:=fold_slice Grid.Q (30000+639) (hardGroups N) (Wheel.Full.PackedSeed.rowSeed 30000) (l:=d) (by dsimp [d];omega)
  rw [show 30000+639-d=l+639 by dsimp [d];omega,←seed] at sh
  exact sh

end LegendreP2.Greaves.JointImplicitWheel
