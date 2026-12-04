import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all five physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkUpper (k : Fin 5) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-977)/1
    (1-r)*248312984069611+r*248044778186364+4498354385505*(trim k-977:ℕ)
  else
    let r := (((trim k):ℝ)-977)/2
    (1-r)*249707202544214+r*249168381090141+4524615538155*(trim k-977:ℕ)

theorem physical_mark_tail (k : Fin 5) :
    (trim k:ℝ)*(∑ i∈Icc 223 ((trim k-1)/4), FineD9.markedBitWords (tables k 194) 0 194 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 977 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 978 := by unfold trim localHeight at *; omega
    let t : Fin 2 := ⟨trim k-977,by omega⟩
    have geometry : Shared2000.Readout.shift (localHeight k)+4*trim k=4+4*978 := by
      unfold Shared2000.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2000.Through252.row1
      (tape:=markTape1996) (base:=977) (stop:=978) (firstMark:=223) (Z:=194) (lastShift:=4)
      markTape1996_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*223=892 by decide,commonMark1996_lo,commonMark1996_hi,Nat.cast_ofNat,
      show (978:ℝ)-977=1 by norm_num] at fromTape
    have extra : (extraMarkWord markTape1996 977 978 892 (trim k-977):ℝ) ≤ 4498354385505*(trim k-977:ℕ) := by
      exact_mod_cast extraMark1996 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 979 := by unfold trim localHeight at *; omega
    let t : Fin 3 := ⟨trim k-977,by omega⟩
    have geometry : Shared1999.Readout.shift (localHeight k)+4*trim k=0+4*979 := by
      unfold Shared1999.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared1999.Through252.row1
      (tape:=markTape1995) (base:=977) (stop:=979) (firstMark:=223) (Z:=194) (lastShift:=0)
      markTape1995_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*223=892 by decide,commonMark1995_lo,commonMark1995_hi,Nat.cast_ofNat,
      show (979:ℝ)-977=2 by norm_num] at fromTape
    have extra : (extraMarkWord markTape1995 977 979 892 (trim k-977):ℝ) ≤ 4524615538155*(trim k-977:ℕ) := by
      exact_mod_cast extraMark1995 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand1995Through2000
