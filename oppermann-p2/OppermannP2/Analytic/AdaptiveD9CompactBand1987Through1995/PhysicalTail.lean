import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all eight physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkUpper (k : Fin 8) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-974)/3
    (1-r)*255191228329828+r*254362950118828+4565389486590*(trim k-974:ℕ)
  else
    let r := (((trim k):ℝ)-974)/3
    (1-r)*256634438194126+r*255801506647564+4582768983090*(trim k-974:ℕ)

theorem physical_mark_tail (k : Fin 8) :
    (trim k:ℝ)*(∑ i∈Icc 222 ((trim k-1)/4), FineD9.markedBitWords (tables k 193) 0 193 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 974 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 977 := by unfold trim; omega
    let t : Fin 4 := ⟨trim k-974,by omega⟩
    have geometry : Shared1994.Readout.shift (localHeight k)+4*trim k=0+4*977 := by
      unfold Shared1994.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared1994.Through193.output
      (tape:=markTape1988) (base:=974) (stop:=977) (firstMark:=222) (Z:=193) (lastShift:=0)
      markTape1988_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*222=888 by decide,commonMark1988_lo,commonMark1988_hi,Nat.cast_ofNat,
      show (977:ℝ)-974=3 by norm_num] at fromTape
    have extra : (extraMarkWord markTape1988 974 977 888 (trim k-974):ℝ) ≤ 4565389486590*(trim k-974:ℕ) := by
      exact_mod_cast extraMark1988 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 977 := by unfold trim; omega
    let t : Fin 4 := ⟨trim k-974,by omega⟩
    have geometry : Shared1995.Readout.shift (localHeight k)+4*trim k=4+4*977 := by
      unfold Shared1995.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared1995.Through193.output
      (tape:=markTape1987) (base:=974) (stop:=977) (firstMark:=222) (Z:=193) (lastShift:=4)
      markTape1987_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*222=888 by decide,commonMark1987_lo,commonMark1987_hi,Nat.cast_ofNat,
      show (977:ℝ)-974=3 by norm_num] at fromTape
    have extra : (extraMarkWord markTape1987 974 977 888 (trim k-974):ℝ) ≤ 4582768983090*(trim k-974:ℕ) := by
      exact_mod_cast extraMark1987 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand1987Through1995
