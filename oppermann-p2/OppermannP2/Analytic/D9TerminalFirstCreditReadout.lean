import OppermannP2.Analytic.D9TerminalFirstReadout

/-! Read the separated terminal mesh from truncated certified lower lanes. -/

namespace OppermannP2.D9TerminalFirst

open Finset LegendreP2 FineD9
open HalfTable (Table)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed
open HalfTable.Packed.HighReadout
open LegendreP2.FiniteSieve.SimdWords (digit digit_drop drop)
open private read_mesh start_end from OppermannP2.Analytic.D9TerminalFirstPairs

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1500000

private def tails : Fin 24 → ℕ := ![
  packedLowerTail% TerminalStride806.row8, 5000,
  packedLowerTail% TerminalStride806.row16, 5000,
  packedLowerTail% TerminalStride806.row24, 5000,
  packedLowerTail% TerminalStride806.row32, 5000,
  packedLowerTail% TerminalStride806.row40, 5000,
  packedLowerTail% TerminalStride806.row48, 5000,
  packedLowerTail% TerminalStride806.row56, 5000,
  packedLowerTail% TerminalStride806.output, 5000,
  packedLowerTail% TerminalStride870.row8, 5000,
  packedLowerTail% TerminalStride870.row16, 5000,
  packedLowerTail% TerminalStride870.row24, 5000,
  packedLowerTail% TerminalStride870.row32, 5000,
  packedLowerTail% TerminalStride870.row40, 5000,
  packedLowerTail% TerminalStride870.row48, 5000,
  packedLowerTail% TerminalStride870.row56, 5000,
  packedLowerTail% TerminalStride870.output, 5000,
  packedLowerTail% TerminalStride934.row8, 5000,
  packedLowerTail% TerminalStride934.row16, 5000,
  packedLowerTail% TerminalStride934.row24, 5000,
  packedLowerTail% TerminalStride934.row32, 5000,
  packedLowerTail% TerminalStride934.row40, 5000,
  packedLowerTail% TerminalStride934.row48, 5000,
  packedLowerTail% TerminalStride934.row56, 5000,
  packedLowerTail% TerminalStride934.output, 5000]

private theorem tails_eq (i : Fin 24) : drop (lane (HighD3TerminalBank.rows i) false) 5000=tails i := by
  fin_cases i <;> rfl

def creditTail (q : ℕ) : ℕ :=
  if room : (q-750)/8<24 then tails ⟨(q-750)/8,room⟩ else 0

private theorem creditTail_eq (q : ℕ) : drop (lane (packedTable q) false) 5000=creditTail q := by
  unfold creditTail packedTable
  split
  · exact tails_eq _
  · rfl

def creditTable (q : ℕ) : Table := fun _ address =>
  digit (creditTail q) ((address+3)/4-5000)

def creditWord (h : ℕ) : ℕ := ∑ tile∈mesh h,
  tile.credit (creditTable tile.leftEnd) (offset h) 742 (4*(h+1)) 3626

theorem credit_eq {h : ℕ} (last : h<1860) : meshWord h = creditWord h := by
  unfold meshWord creditWord
  apply sum_congr rfl
  intro tile member
  obtain ⟨i,_,j,_,rfl⟩ := read_mesh member
  have enough : 5000 ≤ (rectanglePairAddress (4*((box i j).leftEnd-(box i j).leftStart))
      (4*((box i j).rightEnd-(box i j).rightStart)) (offset h) (4*(box i j).leftStart)
      (4*(box i j).rightStart)+3)/4 := by
    unfold box rectanglePairAddress offset
    split_ifs <;> dsimp <;> omega
  simp only [QuarterRectangle.credit,rectanglePairCreditWord,creditTable,←creditTail_eq,
    digit_drop,Nat.add_sub_of_le enough,expandQuarter,HalfTable.Packed.read]

private def indexedBox (i : ℕ×ℕ) : QuarterRectangle := box i.1 i.2

private theorem indexedBox_injective : Function.Injective indexedBox := by
  rintro ⟨i,j⟩ ⟨k,l⟩ same
  have left : (box i j).leftStart = (box k l).leftStart := congrArg QuarterRectangle.leftStart same
  rw [(start_end i j).1,(start_end k l).1] at left
  have p : i=k := by omega
  subst k
  have right_end (j : ℕ) : (box i j).rightEnd = 750+8*i+32*j := by
    unfold box
    split <;> dsimp <;> omega
  have right : (box i j).rightEnd = (box i l).rightEnd := congrArg QuarterRectangle.rightEnd same
  rw [right_end j,right_end l] at right
  exact Prod.ext rfl (by omega)

private theorem mesh_as_image (h : ℕ) : mesh h =
    ((range 24 ×ˢ range 100).filter (fun i => (indexedBox i).address (offset h)<28913)).image indexedBox := by
  ext tile
  constructor
  · intro ht
    obtain ⟨pre,live⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp pre
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,live⟩,rfl⟩
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨room,live⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,room,rfl⟩,live⟩

def creditGroup (h i : ℕ) : ℕ :=
  ((List.range 100).map fun j =>
    let tile := box i j
    if tile.address (offset h)<28913 then
      tile.credit (creditTable tile.leftEnd) (offset h) 742 (4*(h+1)) 3626 else 0).sum

theorem credit_by_groups (h : ℕ) : creditWord h = (∑ i∈range 24, creditGroup h i) := by
  unfold creditWord creditGroup
  rw [mesh_as_image,Finset.sum_image (fun _ _ _ _ h => indexedBox_injective h),sum_filter,sum_product]
  apply sum_congr rfl
  intro i _
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rfl

#print axioms credit_eq
#print axioms credit_by_groups

end OppermannP2.D9TerminalFirst
