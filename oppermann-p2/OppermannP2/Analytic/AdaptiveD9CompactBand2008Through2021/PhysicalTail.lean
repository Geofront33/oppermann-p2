import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all thirteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkUpper (k : Fin 13) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-983)/6
    (1-r)*240290937533163+r*238753989743048+4513103137129*(trim k-983:ℕ)
  else
    let r := (((trim k):ℝ)-983)/5
    (1-r)*238920385529825+r*237645491309994+4486988686659*(trim k-983:ℕ)

theorem physical_mark_tail (k : Fin 13) :
    (trim k:ℝ)*(∑ i∈Icc 225 ((trim k-1)/4), FineD9.markedBitWords (tables k 196) 0 196 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 983 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 989 := by unfold trim; omega
    let t : Fin 7 := ⟨trim k-983,by omega⟩
    have geometry : Shared2020.Readout.shift (localHeight k)+4*trim k=0+4*989 := by
      unfold Shared2020.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2020.Through252.row3
      (tape:=markTape2008) (base:=983) (stop:=989) (firstMark:=225) (Z:=196) (lastShift:=0)
      markTape2008_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*225=900 by decide,commonMark2008_lo,commonMark2008_hi,Nat.cast_ofNat,
      show (989:ℝ)-983=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2008 983 989 900 (trim k-983):ℝ) ≤ 4513103137129*(trim k-983:ℕ) := by
      exact_mod_cast extraMark2008 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 988 := by unfold localHeight trim at *; omega
    let t : Fin 6 := ⟨trim k-983,by omega⟩
    have geometry : Shared2021.Readout.shift (localHeight k)+4*trim k=4+4*988 := by
      unfold Shared2021.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2021.Through252.row3
      (tape:=markTape2009) (base:=983) (stop:=988) (firstMark:=225) (Z:=196) (lastShift:=4)
      markTape2009_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*225=900 by decide,commonMark2009_lo,commonMark2009_hi,Nat.cast_ofNat,
      show (988:ℝ)-983=5 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2009 983 988 900 (trim k-983):ℝ) ≤ 4486988686659*(trim k-983:ℕ) := by
      exact_mod_cast extraMark2009 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand2008Through2021
