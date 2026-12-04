import OppermannP2.D9GroupedPairGrowth
import OppermannP2.Analytic.D9TerminalPairs

/-! Disjoint unit-score pair tiles with reusable cofactor rows. -/

namespace OppermannP2.D9Terminal

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix)
open DyadicPrimeMass (Theta4 boundary)
open private refund_mono from OppermannP2.Analytic.D9TerminalPairs

def scoreOffset (a : ℕ) : ℕ := 2*(14432-a)+16

def unitBox (z i j : ℕ) : QuarterRectangle :=
  ⟨z+i,z+i+1,z+i+j,z+i+j+1⟩

theorem unitBox_end (z i j : ℕ) : (unitBox z i j).leftEnd=z+i+1 := rfl

private theorem unitBox_valid (z i j : ℕ) : (unitBox z i j).Admissible z := by
  change z ≤ z+i ∧ z+i < z+i+1 ∧ z+i+j < z+i+j+1 ∧
    ((z+i=z+i+j ∧ z+i+1=z+i+j+1) ∨ z+i+1 ≤ z+i+j)
  by_cases h : j=0
  · subst j
    omega
  · omega

private theorem unitBox_apart (z : ℕ) {i j k l : ℕ} (ne : unitBox z i j ≠ unitBox z k l) :
    (unitBox z i j).Separated (unitBox z k l) := by
  have different : i≠k ∨ j≠l := by
    by_cases eq : i=k
    · exact Or.inr (fun eq' => ne (by rw [eq,eq']))
    · exact Or.inl eq
  unfold QuarterRectangle.Separated unitBox
  dsimp only
  omega

private theorem unitBox_injective (z : ℕ) :
    Function.Injective (fun ij : ℕ×ℕ => unitBox z ij.1 ij.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have lft := congrArg QuarterRectangle.leftStart h
  have rgt := congrArg QuarterRectangle.rightStart h
  simp only [unitBox] at lft rgt
  exact Prod.ext (by omega) (by omega)

def knownUnitBox (a z J Y : ℕ) (ij : ℕ×ℕ) : Prop :=
  let b := unitBox z ij.1 ij.2
  b.address (scoreOffset a)<28913 ∧ Y+b.leftEnd+b.rightEnd≤J

instance (a z J Y : ℕ) (ij : ℕ×ℕ) : Decidable (knownUnitBox a z J Y ij) := by
  unfold knownUnitBox
  infer_instance

def unitGrid (a z J Y rows cols : ℕ) : Finset QuarterRectangle :=
  ((range rows ×ˢ range cols).filter (knownUnitBox a z J Y)).image (fun ij => unitBox z ij.1 ij.2)

def unitCredit (t : ℕ→Table) (a z J Y rows cols : ℕ) : ℕ :=
  ∑ b∈unitGrid a z J Y rows cols,b.credit (t b.leftEnd) (scoreOffset a) z J Y

def unitRowCredit (t : ℕ→Table) (a z J Y cols i : ℕ) : ℕ :=
  ((List.range cols).map fun j =>
    if knownUnitBox a z J Y (i,j) then
      let b := unitBox z i j
      b.credit (t b.leftEnd) (scoreOffset a) z J Y
    else 0).sum

theorem unitCredit_by_rows (t : ℕ→Table) (a z J Y rows cols : ℕ) :
    unitCredit t a z J Y rows cols = ∑ i∈range rows,unitRowCredit t a z J Y cols i := by
  unfold unitCredit unitGrid
  rw [Finset.sum_image (fun _ _ _ _ h => unitBox_injective z h),sum_filter,sum_product]
  apply sum_congr rfl
  intro i _
  unfold unitRowCredit
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem unitCredit_congr (t u : ℕ→Table) {a z J Y rows cols : ℕ}
    (same : ∀ i<rows, ∀ j<cols, knownUnitBox a z J Y (i,j) →
      let b := unitBox z i j
      t b.leftEnd false (b.address (scoreOffset a))=u b.leftEnd false (b.address (scoreOffset a))) :
    unitCredit t a z J Y rows cols=unitCredit u a z J Y rows cols := by
  unfold unitCredit unitGrid
  apply sum_congr rfl
  intro b hb
  obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hb
  obtain ⟨bounds,known⟩ := mem_filter.mp ij
  obtain ⟨ir,jr⟩ := mem_product.mp bounds
  let b := unitBox z i j
  have sameAddress : rectanglePairAddress (4*(b.leftEnd-b.leftStart)) (4*(b.rightEnd-b.rightStart))
      (scoreOffset a) (4*b.leftStart) (4*b.rightStart)=b.address (scoreOffset a) := by
    unfold rectanglePairAddress QuarterRectangle.address b unitBox
    dsimp only
    omega
  unfold QuarterRectangle.credit rectanglePairCreditWord
  rw [sameAddress,same i (mem_range.mp ir) j (mem_range.mp jr) known]

theorem unitCredit_sound (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n A a z J₀ J Y rows cols : ℕ} (hn : 2≤n) (hA : 1≤A) (hz : 160≤z)
    (yp : 0<Y) (jy : Y≤J₀) (higher : J₀≤J) (t : ℕ→Table)
    (table : ∀ i<rows, Bounds (scoreOffset a) n A 28913 (quarterPrefix (z+i+1)) (t (z+i+1))) :
    (unitCredit t a z J₀ Y rows cols:ℝ)*Y*halfTableVolume n z ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary z),halfTent n A m*refund (J:ℝ) Y m := by
  let tiles := unitGrid a z J₀ Y rows cols
  have read {b : QuarterRectangle} (hb : b∈tiles) :
      ∃ i<rows, ∃ j, knownUnitBox a z J₀ Y (i,j) ∧ b=unitBox z i j := by
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hb
    exact ⟨i,mem_range.mp (mem_product.mp (mem_filter.mp hi).1).1,j,(mem_filter.mp hi).2,rfl⟩
  have sound := QuarterRectangle.credit_sum_sound theta ratio hn hA hz yp jy tiles t
    (fun b hb => by
      obtain ⟨i,_,j,room,rfl⟩ := read hb
      exact ⟨unitBox_valid z i j,room.1⟩)
    (fun b hb c hc different => by
      obtain ⟨i,_,j,_,rfl⟩ := read hb
      obtain ⟨k,_,l,_,rfl⟩ := read hc
      exact unitBox_apart z different)
    (fun b hb => by
      obtain ⟨i,hi,j,_,rfl⟩ := read hb
      exact table i hi)
  refine sound.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun m _ => ?_)) (by positivity))
  exact mul_le_mul_of_nonneg_left (refund_mono (Nat.cast_le.mpr higher) Y m) (le_max_left _ _)

#print axioms unitCredit_by_rows
#print axioms unitCredit_sound

end OppermannP2.D9Terminal
