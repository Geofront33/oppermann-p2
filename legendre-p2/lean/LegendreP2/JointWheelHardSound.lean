module

public import LegendreP2.JointWheelHard6
public import LegendreP2.JointHardSound

@[expose] public section

namespace LegendreP2.Greaves.JointWheel
open Finset FiniteSieve MarkBuckets Cutpoints Simd
open First (hardSegment Descriptor)
open SoftRows (hardAdvance stages_agree)
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

private theorem upto112 : hardAdvance 2464 48 64 initial=some Hard0.output :=
  Hard0.transition

private theorem upto176 : hardAdvance 2464 48 128 initial=some Hard1.output :=
  @SoftRows.hardAdvance_join 2464 48 64 64 initial Hard0.output Hard1.output upto112 Hard1.transition

private theorem upto240 : hardAdvance 2464 48 192 initial=some Hard2.output :=
  @SoftRows.hardAdvance_join 2464 48 128 64 initial Hard1.output Hard2.output upto176 Hard2.transition

private theorem upto304 : hardAdvance 2464 48 256 initial=some Hard3.output :=
  @SoftRows.hardAdvance_join 2464 48 192 64 initial Hard2.output Hard3.output upto240 Hard3.transition

private theorem upto368 : hardAdvance 2464 48 320 initial=some Hard4.output :=
  @SoftRows.hardAdvance_join 2464 48 256 64 initial Hard3.output Hard4.output upto304 Hard4.transition

private theorem upto416 : hardAdvance 2464 48 368 initial=some Hard5.output :=
  @SoftRows.hardAdvance_join 2464 48 320 48 initial Hard4.output Hard5.output upto368 Hard5.transition

private theorem upto448 : hardAdvance 2464 48 400 initial=some Hard6.output :=
  @SoftRows.hardAdvance_join 2464 48 368 32 initial Hard5.output Hard6.output upto416 Hard6.transition

def hardGroups (N : ℕ) := (hardSegment 48 N).map Descriptor.group
def baseTable (l N : ℕ) := (hardGroups N).foldl (fun t g=>step Grid.Q (l+639) g t)
  (Wheel.Full.PackedSeed.rowSeed l)

theorem hard_agree :
    Agrees words 6559 (strideTable 4 (baseTable 25600 400)) Hard6.output := by
  have ok (g : Group) (hg : g∈hardGroups 400) : 0<g.score ∧ 4∣g.score := by
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hg
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hd
    change 0<260+4*(48+j) ∧ 4∣260+4*(48+j);omega
  have base : First.projection 0 (Wheel.Full.PackedSeed.rowSeed 25600)=strideTable 4 (Wheel.Full.PackedSeed.rowSeed 25600) := by
    simp [First.projection,slice,strideTable]
  have init := Eq.mpr (congrArg (fun s=>Agrees words (SoftRows.bound 2464) s (initial)) base)
    (initial_eq ▸ Wheel.Full.PackedSeed.extended_agrees 2464)
  have result := stages_agree 2464 (l:=0) (Nat.zero_le _) (hardGroups 400) ok init upto448
  have proj (t : Table) : First.projection 0 t=strideTable 4 t := by simp [First.projection,slice,strideTable]
  rw [proj] at result
  exact result

theorem hard_slice {l : ℕ} (hi : l≤25600) (N : ℕ) :
    baseTable l N=slice (baseTable 25600 N) (25600-l) := by
  let d:=25600-l
  have cells (s : ℕ) : ((d+s:ℕ):ℤ)-(25600+127:ℕ)=(s:ℤ)-(l+127:ℕ) := by
    dsimp only [d];push_cast;omega
  have seed : Wheel.Full.PackedSeed.rowSeed l=slice (Wheel.Full.PackedSeed.rowSeed 25600) d := by
    apply congrArg₂ Table.mk <;> funext s <;> simp only [Wheel.Full.PackedSeed.rowSeed,slice,Wheel.Full.seed,cells]
  have sh:=fold_slice Grid.Q (25600+639) (hardGroups N) (Wheel.Full.PackedSeed.rowSeed 25600) (l:=d) (by dsimp [d];omega)
  rw [show 25600+639-d=l+639 by dsimp [d];omega,←seed] at sh
  exact sh

theorem base_sound {l n : ℕ} (lo : 4096≤l) (hl : 2^l≤(n+1)^128) {N : ℕ} (bound : N≤400) :
    Sound Grid.Q n (l+639) (First.prior (448+4*N)) (baseTable l N) := by
  induction N with
  | zero =>
    have power : (edge 448)^2=128 := by
      rw [edge,←Real.rpow_mul_natCast (by norm_num)]
      norm_num
    have pos : 0<edge 448 := by unfold edge;positivity
    have lb : 11<edge 448 := by
      by_contra! bad
      have eq:=sq_le_sq₀ pos.le (by norm_num : (0:ℝ)≤11) |>.mpr bad
      linarith only [eq,power]
    have ub : edge 448≤12 := by
      by_contra! bad
      have eq:=sq_lt_sq₀ (by norm_num : (0:ℝ)≤12) pos.le |>.mpr bad
      linarith only [eq,power]
    have cc : ⌈edge 448⌉₊=12 := by
      have l : 11<⌈edge 448⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast lb)
      have u : ⌈edge 448⌉₊≤12 := Nat.ceil_le.mpr (by exact_mod_cast ub)
      omega
    have same : First.prior 448=Wheel.Full.primes := by
      unfold First.prior
      norm_num only [Nat.cast_ofNat]
      rw [cc]
      decide +kernel
    change Sound _ _ _ (First.prior 448) _
    rw [same]
    exact Wheel.Full.row_seed_sound lo hl
  | succ N ih =>
    have cert:=First.cell_certificate (upper:=l+639) (a:=448+4*N) (b:=452+4*N) (by omega) (by omega)
    have full : Certifies Grid.Q (l+639) (bucket (448+4*N) (452+4*N)) (First.cell (448+4*N) (452+4*N)).group := by
      refine ⟨cert.score_pos,?_,cert.primes,cert.scored,?_⟩
      · simp [First.cell,Descriptor.group,Bank.numbers_eq (by omega : 452+4*N≤2816)]
      · intro i hi;simpa using cert.enclosure i hi
    have res:=step_sound full (ih (by omega)) (by decide) (fun p hp=>(Nat.mem_primesBelow.mp hp).2) First.bucket_disjoint
    rw [First.prior_union (by omega : 448+4*N≤452+4*N)] at res
    have split : hardGroups (N+1)=hardGroups N++[(First.cell (448+4*N) (452+4*N)).group] := by
      simp only [hardGroups,hardSegment,List.range_succ,List.map_append,List.map_cons,List.map_nil]
      rw [show 256+4*(48+N)=448+4*N by omega,show 260+4*(48+N)=452+4*N by omega]
    rw [baseTable,split,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simpa only [baseTable,show 448+4*(N+1)=452+4*N by omega] using res

end LegendreP2.Greaves.JointWheel
