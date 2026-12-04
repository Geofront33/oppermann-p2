module

public import LegendreP2.JointHard7
public import LegendreP2.GreavesSoftRowsAgreement
public import LegendreP2.BuchstabFineSound

@[expose] public section

namespace LegendreP2.Greaves.Joint25600
open Finset FiniteSieve MarkBuckets Cutpoints Simd
open First (hardSegment Descriptor)
open SoftRows (hardAdvance stages_agree)
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

private theorem upto128 : hardAdvance 2464 0 128 (SoftRows.startWords 2464)=some Hard1.output :=
  @SoftRows.hardAdvance_join 2464 0 64 64 (SoftRows.startWords 2464) Hard0.output Hard1.output
    Hard0.transition Hard1.transition

private theorem upto192 : hardAdvance 2464 0 192 (SoftRows.startWords 2464)=some Hard2.output :=
  @SoftRows.hardAdvance_join 2464 0 128 64 (SoftRows.startWords 2464) Hard1.output Hard2.output
    upto128 Hard2.transition

private theorem upto256 : hardAdvance 2464 0 256 (SoftRows.startWords 2464)=some Hard3.output :=
  @SoftRows.hardAdvance_join 2464 0 192 64 (SoftRows.startWords 2464) Hard2.output Hard3.output
    upto192 Hard3.transition

private theorem upto320 : hardAdvance 2464 0 320 (SoftRows.startWords 2464)=some Hard4.output :=
  @SoftRows.hardAdvance_join 2464 0 256 64 (SoftRows.startWords 2464) Hard3.output Hard4.output
    upto256 Hard4.transition

private theorem upto384 : hardAdvance 2464 0 384 (SoftRows.startWords 2464)=some Hard5.output :=
  @SoftRows.hardAdvance_join 2464 0 320 64 (SoftRows.startWords 2464) Hard4.output Hard5.output
    upto320 Hard5.transition

private theorem upto416 : hardAdvance 2464 0 416 (SoftRows.startWords 2464)=some Hard6.output :=
  @SoftRows.hardAdvance_join 2464 0 384 32 (SoftRows.startWords 2464) Hard5.output Hard6.output
    upto384 Hard6.transition

private theorem upto448 : hardAdvance 2464 0 448 (SoftRows.startWords 2464)=some Hard7.output :=
  @SoftRows.hardAdvance_join 2464 0 416 32 (SoftRows.startWords 2464) Hard6.output Hard7.output
    upto416 Hard7.transition

theorem allHard : hardAdvance 2464 0 448 (SoftRows.startWords 2464)=some Hard7.output := upto448

def hardGroups (N : ℕ) := (hardSegment 0 N).map Descriptor.group
def baseTable (l N : ℕ) := (hardGroups N).foldl (fun t g=>step Grid.Q (l+639) g t)
  (BuchstabTwoCut.Fine.initial l)

theorem hard_agree :
    Agrees words 6559 (strideTable 4 (baseTable 25600 448)) Hard7.output := by
  have ok (g : Group) (hg : g∈hardGroups 448) : 0<g.score ∧ 4∣g.score := by
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hg
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hd
    change 0<260+4*(0+j) ∧ 4∣260+4*(0+j);omega
  have base : First.projection 0 (SoftRows.seed 2464)=strideTable 4 (SoftRows.seed 2464) := by
    simp [First.projection,slice,strideTable]
  have init := Eq.mpr (congrArg (fun s=>Agrees words (SoftRows.bound 2464) s (SoftRows.startWords 2464)) base)
    (SoftRows.seed_agrees 2464)
  have result := stages_agree 2464 (l:=0) (Nat.zero_le _) (hardGroups 448) ok init allHard
  have proj (t : Table) : First.projection 0 t=strideTable 4 t := by simp [First.projection,slice,strideTable]
  rw [proj] at result
  exact result

theorem hard_slice {l : ℕ} (hi : l≤25600) (N : ℕ) :
    baseTable l N=slice (baseTable 25600 N) (25600-l) := by
  let d:=25600-l
  have cells (s : ℕ) : ((d+s:ℕ):ℤ)-(25600+127:ℕ)=(s:ℤ)-(l+127:ℕ) := by
    dsimp only [d];push_cast;omega
  have seed : BuchstabTwoCut.Fine.initial l=slice (BuchstabTwoCut.Fine.initial 25600) d := by
    apply congrArg₂ Table.mk <;> funext s <;> simp only [BuchstabTwoCut.Fine.initial,slice,Wheel.Six.seed,cells]
  have sh:=fold_slice Grid.Q (25600+639) (hardGroups N) (BuchstabTwoCut.Fine.initial 25600) (l:=d) (by dsimp [d];omega)
  rw [show 25600+639-d=l+639 by dsimp [d];omega,←seed] at sh
  exact sh

theorem base_sound {l n : ℕ} (lo : 4096≤l) (hl : 2^l≤(n+1)^128) {N : ℕ} (bound : N≤576) :
    Sound Grid.Q n (l+639) (First.prior (256+4*N)) (baseTable l N) := by
  induction N with
  | zero =>
    have same : First.prior 256=({2,3}:Finset ℕ) := by
      change (BuchstabTwoCut.Fine.cut 256).primesBelow=_
      rw [show BuchstabTwoCut.Fine.cut 256=2^2 from BuchstabTwoCut.Fine.cut_bit 2]
      decide +kernel
    change Sound _ _ _ (First.prior 256) _
    rw [same]
    exact Wheel.Six.row_seed_sound lo hl
  | succ N ih =>
    have cert:=First.cell_certificate (upper:=l+639) (a:=256+4*N) (b:=260+4*N) (by omega) (by omega)
    have full : Certifies Grid.Q (l+639) (bucket (256+4*N) (260+4*N)) (First.cell (256+4*N) (260+4*N)).group := by
      refine ⟨cert.score_pos,?_,cert.primes,cert.scored,?_⟩
      · simp [First.cell,Descriptor.group,Bank.numbers_eq (by omega : 260+4*N≤2816)]
      · intro i hi;simpa using cert.enclosure i hi
    have res:=step_sound full (ih (by omega)) (by decide) (fun p hp=>(Nat.mem_primesBelow.mp hp).2) First.bucket_disjoint
    rw [First.prior_union (by omega : 256+4*N≤260+4*N)] at res
    have split : hardGroups (N+1)=hardGroups N++[(First.cell (256+4*N) (260+4*N)).group] := by
      simp [hardGroups,hardSegment,List.range_succ,List.map_append]
    rw [baseTable,split,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simpa only [baseTable,show 256+4*(N+1)=260+4*N by omega] using res

end LegendreP2.Greaves.Joint25600
