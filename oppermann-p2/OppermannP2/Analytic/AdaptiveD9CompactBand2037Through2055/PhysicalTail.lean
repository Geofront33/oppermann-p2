import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all eighteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2037Through2055

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkUpper (k : Fin 18) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-997)/8
    (1-r)*245310400340728+r*243250633316029+4518121065709*(trim k-997:ℕ)
  else
    let r := (((trim k):ℝ)-997)/8
    (1-r)*246671419632420+r*244600295181759+4534930798646*(trim k-997:ℕ)

theorem physical_mark_tail (k : Fin 18) :
    (trim k:ℝ)*(∑ i∈Icc 228 ((trim k-1)/4), FineD9.markedBitWords (tables k 198) 0 198 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 997 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1005 := by unfold trim; omega
    let t : Fin 9 := ⟨trim k-997,by omega⟩
    have geometry : Shared2054.Readout.shift (localHeight k)+4*trim k=0+4*1005 := by
      unfold Shared2054.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2054.Through252.row5
      (tape:=markTape2038) (base:=997) (stop:=1005) (firstMark:=228) (Z:=198) (lastShift:=0)
      markTape2038_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*228=912 by decide,commonMark2038_lo,commonMark2038_hi,Nat.cast_ofNat,
      show (1005:ℝ)-997=8 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2038 997 1005 912 (trim k-997):ℝ) ≤ 4518121065709*(trim k-997:ℕ) := by
      exact_mod_cast extraMark2038 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1005 := by unfold trim; omega
    let t : Fin 9 := ⟨trim k-997,by omega⟩
    have geometry : Shared2055.Readout.shift (localHeight k)+4*trim k=4+4*1005 := by
      unfold Shared2055.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2055.Through252.row5
      (tape:=markTape2037) (base:=997) (stop:=1005) (firstMark:=228) (Z:=198) (lastShift:=4)
      markTape2037_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*228=912 by decide,commonMark2037_lo,commonMark2037_hi,Nat.cast_ofNat,
      show (1005:ℝ)-997=8 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2037 997 1005 912 (trim k-997):ℝ) ≤ 4534930798646*(trim k-997:ℕ) := by
      exact_mod_cast extraMark2037 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand2037Through2055
