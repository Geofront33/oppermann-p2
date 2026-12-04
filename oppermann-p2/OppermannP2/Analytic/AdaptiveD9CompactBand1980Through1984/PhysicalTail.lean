import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all four physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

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
    let r := (((trim k):ℝ)-970)/1
    (1-r)*256306430373644+r*256027318335133+4568403105961*(trim k-970:ℕ)
  else
    let r := (((trim k):ℝ)-970)/1
    (1-r)*254848735505568+r*254571199295195+4550987175462*(trim k-970:ℕ)

theorem physical_mark_tail (k : Fin 4) :
    (trim k:ℝ)*(∑ i∈Icc 221 ((trim k-1)/4), FineD9.markedBitWords (tables k 193) 0 193 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 970 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 971 := by unfold trim; omega
    let t : Fin 2 := ⟨trim k-970,by omega⟩
    have geometry : Shared1984.Readout.shift (localHeight k)+4*trim k=4+4*971 := by
      unfold Shared1984.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared1984.Through193.output
      (tape:=markTape1980) (base:=970) (stop:=971) (firstMark:=221) (Z:=193) (lastShift:=4)
      markTape1980_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*221=884 by decide,commonMark1980_lo,commonMark1980_hi,Nat.cast_ofNat,
      show (971:ℝ)-970=1 by norm_num] at fromTape
    have extra : (extraMarkWord markTape1980 970 971 884 (trim k-970):ℝ) ≤ 4568403105961*(trim k-970:ℕ) := by
      exact_mod_cast extraMark1980 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 971 := by unfold trim; omega
    let t : Fin 2 := ⟨trim k-970,by omega⟩
    have geometry : Shared1983.Readout.shift (localHeight k)+4*trim k=0+4*971 := by
      unfold Shared1983.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared1983.Through193.output
      (tape:=markTape1981) (base:=970) (stop:=971) (firstMark:=221) (Z:=193) (lastShift:=0)
      markTape1981_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*221=884 by decide,commonMark1981_lo,commonMark1981_hi,Nat.cast_ofNat,
      show (971:ℝ)-970=1 by norm_num] at fromTape
    have extra : (extraMarkWord markTape1981 970 971 884 (trim k-970):ℝ) ≤ 4550987175462*(trim k-970:ℕ) := by
      exact_mod_cast extraMark1981 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand1980Through1984
