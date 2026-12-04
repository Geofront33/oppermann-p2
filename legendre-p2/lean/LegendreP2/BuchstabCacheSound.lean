module

public import LegendreP2.BuchstabFineSound

@[expose] public section

namespace LegendreP2.BuchstabTwoCut.Fine
open FiniteSieve FiniteTriangle Greaves Cutpoints
noncomputable section

def read (t : ℕ→Table) (low score : ℕ) : Table :=
  let i := (score-2432)/64
  let d := (15744-low)/4
  ⟨fun s=>(t i).pos ((s+3)/4+d),fun s=>(t i).neg ((s+3)/4+d)⟩

def Accurate (t : ℕ→Table) := ∀ i<23,∀ x≤First.shortTop,
  (master i).pos (4*x)=(t i).pos x ∧ (master i).neg (4*x)=(t i).neg x

private theorem score_index {r : ℕ} (hr : r∈2432::schedule) :
    ∃ i<23,r=2432+64*i := by
  rcases List.mem_cons.mp hr with rfl|mem
  · exact ⟨0,by decide,by decide⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    exact ⟨j+1,by have := List.mem_range.mp hj;omega,rfl⟩

theorem read_sound {C : ℝ} (hd : Dusart56 C) (t : ℕ→Table) (accurate : Accurate t)
    {low e n : ℕ} (lo : 10968≤low) (hi : low≤15744) (width : e≤low+600)
    (aligned : 4∣low) (hl : 2^low≤(n+1)^128)
    {r : ℕ} (hr : r∈2432::schedule) :
    Sound Grid.Q n (e-48) (cut r).primesBelow (read t low r) := by
  obtain ⟨i,ib,rfl⟩ := score_index hr
  have orig := actual_sound hd (by omega : 4096≤low) hi hl i ib
  intro d s dp sy sc cop u
  let x := (s+3)/4 + (15744-low)/4
  have pal : 4∣15744-low := Nat.dvd_sub (by decide) aligned
  have dx := Nat.div_mul_cancel pal
  have xt : x≤First.shortTop := by dsimp [x,First.shortTop];omega
  have elev : s≤4*((s+3)/4) := by omega
  have stop : 4*((s+3)/4)≤low+639 := by omega
  have res := orig d _ dp stop (sc.trans (Nat.pow_le_pow_right (by decide) elev)) cop u
  rw [actual_slice hi] at res
  obtain ⟨hp,hn⟩ := accurate i ib x xt
  have index : (2432+64*i-2432)/64=i := by omega
  have cell : 15744-low+4*((s+3)/4) = 4*x := by dsimp [x];omega
  cases u
  · simpa only [Table.atSign,Bool.false_eq_true,if_false,slice,cell,hn,read,index] using res
  · simpa only [Table.atSign,if_true,slice,cell,hp,read,index] using res

theorem span_of_cache {C : ℝ} (hd : Dusart56 C) (t : ℕ→Table) (accurate : Accurate t)
    {low e n : ℕ} (lo : 10968≤low) (ord : low≤e) (hi : e≤14456) (width : e≤low+600)
    (aligned : 4∣low) (hl : 2^low≤(n+1)^128) (hu : (n+1)^128≤2^(e+8))
    (pos : 0<multiSpanNet (read t low) low e (SimdReciprocal.bins 19)) : InSquare n :=
  inSquare_of_spanNet hd _ lo ord width hl hu
    (fun _ h=>read_sound hd t accurate lo (by omega) width aligned hl h) pos

end
end LegendreP2.BuchstabTwoCut.Fine
