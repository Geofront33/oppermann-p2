import OppermannP2.D9GroupedPair
import OppermannP2.HalfTableHighD3TerminalBank
import OppermannP2.Analytic.CompactThetaVerified
import OppermannP2.Analytic.SchoenfeldSieveInputs

/-! The first terminal band's physical refund mesh, with full right cells. -/

namespace OppermannP2.D9TerminalFirst

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Table scale halfTableVolume)
open HalfTable.Packed (Rows expandQuarter)
open DyadicPrimeMass (boundary)

set_option exponentiation.threshold 18000
set_option maxRecDepth 60000

def offset (h : ℕ) : ℕ := 2*(14432-4*h)+16

def box (i j : ℕ) : QuarterRectangle :=
  let p := 742+8*i
  let v := p+8
  if j=0 then ⟨p,v,p,v⟩ else ⟨p,v,v+32*(j-1),v+32*j⟩

private theorem start_end (i j : ℕ) : (box i j).leftStart=742+8*i ∧ (box i j).leftEnd=750+8*i := by
  unfold box
  split <;> dsimp <;> omega

private theorem box_admissible (i j : ℕ) : (box i j).Admissible 742 := by
  unfold box QuarterRectangle.Admissible
  split <;> dsimp
  · exact ⟨by omega,by omega,by omega,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨by omega,by omega,by omega,Or.inr (by omega)⟩

private theorem separated {i j k l : ℕ} (different : box i j ≠ box k l) :
    (box i j).Separated (box k l) := by
  rcases lt_trichotomy i k with earlier | same | later
  · left
    rw [(start_end i j).2,(start_end k l).1]
    omega
  · subst k
    have indices : j≠l := fun eq => different (congrArg (box i) eq)
    unfold QuarterRectangle.Separated box
    split_ifs <;> dsimp <;> omega
  · right; left
    rw [(start_end k l).2,(start_end i j).1]
    omega

def mesh (h : ℕ) : Finset QuarterRectangle :=
  ((range 24 ×ˢ range 100).image (fun i : ℕ×ℕ => box i.1 i.2)).filter
    (fun b => b.address (offset h)<28913)

private theorem read_mesh {h : ℕ} {tile : QuarterRectangle} (member : tile ∈ mesh h) :
    ∃ i < 24, ∃ j < 100, tile=box i j := by
  obtain ⟨⟨i,j⟩,part,rfl⟩ := mem_image.mp (mem_filter.mp member).1
  exact ⟨i,mem_range.mp (mem_product.mp part).1,j,mem_range.mp (mem_product.mp part).2,rfl⟩

noncomputable def packedTable (q : ℕ) : Rows :=
  if room : (q-750)/8<24 then HalfTable.Packed.HighD3TerminalBank.rows ⟨(q-750)/8,room⟩ else (0,0)

theorem packed_at (i : Fin 24) :
    packedTable (750+8*i.val) = HalfTable.Packed.HighD3TerminalBank.rows i := by
  unfold packedTable
  have address : (750+8*i.val-750)/8=i.val := by omega
  simp only [address,dite_eq_left i.isLt,Fin.eta]

noncomputable def meshWord (h : ℕ) : ℕ :=
  ∑ tile∈mesh h, tile.credit (expandQuarter (packedTable tile.leftEnd)) (offset h) 742 (4*(h+1)) 3626

theorem mesh_sound {n A h : ℕ} (nh : 2^48 ≤ n) (ha : 1 ≤ A)
    (first : 1837 ≤ h) (last : h < 1860) (height : 2^(4*h) ≤ ((n+1)^2-1)^4) :
    (meshWord h:ℝ)*3626*halfTableVolume n 742 ≤
    (scale:ℝ)*∑ m∈halfSupport n A (boundary 742), halfTent n A m * refund ((4*(h+1):ℕ):ℝ) 3626 m := by
  have theta := CompactThetaCount.theta4
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  unfold meshWord
  apply QuarterRectangle.credit_sum_sound theta ratio (by omega) ha (by decide) (by decide) (by omega)
    (mesh h) (fun q => expandQuarter (packedTable q))
  · intro tile member
    have live := (mem_filter.mp member).2
    obtain ⟨i,_,j,_,rfl⟩ := read_mesh member
    exact ⟨box_admissible i j,live⟩
  · intro tile member tile' member' ne
    obtain ⟨i,_,j,_,rfl⟩ := read_mesh member
    obtain ⟨k,_,l,_,rfl⟩ := read_mesh member'
    exact separated ne
  · intro tile member
    obtain ⟨i,room,j,_,rfl⟩ := read_mesh member
    let idx := (⟨i,room⟩ : Fin 24)
    have named : packedTable (750+8*i)=HalfTable.Packed.HighD3TerminalBank.rows idx := packed_at idx
    rw [(start_end i j).2,named]
    exact HalfTable.Packed.HighD3TerminalBank.table_sound idx (a:=4*h) nh (by omega) height

#print axioms mesh_sound

end OppermannP2.D9TerminalFirst
