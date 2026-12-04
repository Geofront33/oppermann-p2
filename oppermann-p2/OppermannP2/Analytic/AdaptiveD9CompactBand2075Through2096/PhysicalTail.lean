import OppermannP2.Analytic.AdaptiveD9CompactBand2075Through2096.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all twenty-one physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2075Through2096

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkUpper (k : Fin 21) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1015)/9
    (1-r)*251775415850256+r*249440511335584+4539346259193*(trim k-1015:ℕ)
  else
    let r := (((trim k):ℝ)-1015)/10
    (1-r)*253140382653741+r*250534756300821+4563956105339*(trim k-1015:ℕ)

theorem physical_mark_tail (k : Fin 21) :
    (trim k:ℝ)*(∑ i∈Icc 232 ((trim k-1)/4), FineD9.markedBitWords (tables k 202) 0 202 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 1015 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1024 := by unfold trim localHeight at *; omega
    let t : Fin 10 := ⟨trim k-1015,by omega⟩
    have geometry : Shared2096.Readout.shift (localHeight k)+4*trim k=4+4*1024 := by
      unfold Shared2096.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2096.Through252.row9
      (tape:=markTape2076) (base:=1015) (stop:=1024) (firstMark:=232) (Z:=202) (lastShift:=4)
      markTape2076_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*232=928 by decide,commonMark2076_lo,commonMark2076_hi,Nat.cast_ofNat,
      show (1024:ℝ)-1015=9 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2076 1015 1024 928 (trim k-1015):ℝ) ≤ 4539346259193*(trim k-1015:ℕ) := by
      exact_mod_cast extraMark2076 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1025 := by unfold trim localHeight at *; omega
    let t : Fin 11 := ⟨trim k-1015,by omega⟩
    have geometry : Shared2095.Readout.shift (localHeight k)+4*trim k=0+4*1025 := by
      unfold Shared2095.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2095.Through252.row9
      (tape:=markTape2075) (base:=1015) (stop:=1025) (firstMark:=232) (Z:=202) (lastShift:=0)
      markTape2075_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*232=928 by decide,commonMark2075_lo,commonMark2075_hi,Nat.cast_ofNat,
      show (1025:ℝ)-1015=10 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2075 1015 1025 928 (trim k-1015):ℝ) ≤ 4563956105339*(trim k-1015:ℕ) := by
      exact_mod_cast extraMark2075 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand2075Through2096
