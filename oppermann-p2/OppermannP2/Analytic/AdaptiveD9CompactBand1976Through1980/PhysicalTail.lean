import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all four physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkUpper (k : Fin 4) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-968)/1
    (1-r)*264676720984518+r*264387480209896+4600564504217*(trim k-968:ℕ)
  else
    let r := (((trim k):ℝ)-968)/1
    (1-r)*263188755911469+r*262901128905901+4583313106962*(trim k-968:ℕ)

theorem physical_mark_tail (k : Fin 4) :
    (trim k:ℝ)*(∑ i∈Icc 220 ((trim k-1)/4), FineD9.markedBitWords (tables k 192) 0 192 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 968 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 969 := by unfold trim; omega
    let t : Fin 2 := ⟨trim k-968,by omega⟩
    have geometry : Shared1980.Readout.shift (localHeight k)+4*trim k=4+4*969 := by
      unfold Shared1980.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared1980.Through193.row104
      (tape:=markTape1976) (base:=968) (stop:=969) (firstMark:=220) (Z:=192) (lastShift:=4)
      markTape1976_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*220=880 by decide,commonMark1976_lo,commonMark1976_hi,Nat.cast_ofNat,
      show (969:ℝ)-968=1 by norm_num] at fromTape
    have extra : (extraMarkWord markTape1976 968 969 880 (trim k-968):ℝ) ≤ 4600564504217*(trim k-968:ℕ) := by
      exact_mod_cast extraMark1976 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 969 := by unfold trim; omega
    let t : Fin 2 := ⟨trim k-968,by omega⟩
    have geometry : Shared1979.Readout.shift (localHeight k)+4*trim k=0+4*969 := by
      unfold Shared1979.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared1979.Through193.row104
      (tape:=markTape1977) (base:=968) (stop:=969) (firstMark:=220) (Z:=192) (lastShift:=0)
      markTape1977_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*220=880 by decide,commonMark1977_lo,commonMark1977_hi,Nat.cast_ofNat,
      show (969:ℝ)-968=1 by norm_num] at fromTape
    have extra : (extraMarkWord markTape1977 968 969 880 (trim k-968):ℝ) ≤ 4583313106962*(trim k-968:ℕ) := by
      exact_mod_cast extraMark1977 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand1976Through1980
