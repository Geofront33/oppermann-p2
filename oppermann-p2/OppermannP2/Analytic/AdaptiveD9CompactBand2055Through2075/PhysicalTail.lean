import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all twenty physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2055Through2075

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkUpper (k : Fin 20) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1005)/9
    (1-r)*243011261789424+r*240737063760818+4499381250350*(trim k-1005:ℕ)
  else
    let r := (((trim k):ℝ)-1005)/9
    (1-r)*244343239754784+r*242056652400995+4515957159415*(trim k-1005:ℕ)

theorem physical_mark_tail (k : Fin 20) :
    (trim k:ℝ)*(∑ i∈Icc 230 ((trim k-1)/4), FineD9.markedBitWords (tables k 200) 0 200 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 1005 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1014 := by unfold trim; omega
    let t : Fin 10 := ⟨trim k-1005,by omega⟩
    have geometry : Shared2074.Readout.shift (localHeight k)+4*trim k=0+4*1014 := by
      unfold Shared2074.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2074.Through252.row7
      (tape:=markTape2056) (base:=1005) (stop:=1014) (firstMark:=230) (Z:=200) (lastShift:=0)
      markTape2056_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*230=920 by decide,commonMark2056_lo,commonMark2056_hi,Nat.cast_ofNat,
      show (1014:ℝ)-1005=9 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2056 1005 1014 920 (trim k-1005):ℝ) ≤ 4499381250350*(trim k-1005:ℕ) := by
      exact_mod_cast extraMark2056 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1014 := by unfold trim; omega
    let t : Fin 10 := ⟨trim k-1005,by omega⟩
    have geometry : Shared2075.Readout.shift (localHeight k)+4*trim k=4+4*1014 := by
      unfold Shared2075.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2075.Through252.row7
      (tape:=markTape2055) (base:=1005) (stop:=1014) (firstMark:=230) (Z:=200) (lastShift:=4)
      markTape2055_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*230=920 by decide,commonMark2055_lo,commonMark2055_hi,Nat.cast_ofNat,
      show (1014:ℝ)-1005=9 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2055 1005 1014 920 (trim k-1005):ℝ) ≤ 4515957159415*(trim k-1005:ℕ) := by
      exact_mod_cast extraMark2055 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand2055Through2075
