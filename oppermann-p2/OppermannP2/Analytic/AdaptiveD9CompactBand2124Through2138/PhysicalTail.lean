import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2124Through2138

open Finset HalfTable
open AdaptiveD9BandAxes (phase)
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkEnvelope (k : Fin 14) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1039)/6
    (1-r)*251726022524189+r*250202679155705+4509785138884*(trim k-1039:ℕ)
  else
    let r := (((trim k):ℝ)-1039)/6
    (1-r)*250361432708062+r*248846293607378+4493380395279*(trim k-1039:ℕ)

private theorem markEnvelope_sound (k : Fin 14) :
    (trim k:ℝ)*(∑ i∈Icc 238 ((trim k-1)/4), FineD9.markedBitWords (tables k 207) 0 207 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1039 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1045 := by unfold localHeight trim at *; omega
    let t : Fin 7 := ⟨trim k-1039,by omega⟩
    have geometry : Shared2182.Readout.shift (localHeight k)+4*trim k=92+4*1045 := by
      unfold Shared2182.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2182.Through252.row14
      (tape:=markTape2124) (base:=1039) (stop:=1045) (firstMark:=238) (Z:=207) (lastShift:=92)
      markTape2124_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*238=952 by decide,commonMark2124_lo,commonMark2124_hi,Nat.cast_ofNat,
      show (1045:ℝ)-1039=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2124 1039 1045 952 (trim k-1039):ℝ) ≤ 4509785138884*(trim k-1039:ℕ) := by
      exact_mod_cast extraMark2124 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1045 := by unfold localHeight trim at *; omega
    let t : Fin 7 := ⟨trim k-1039,by omega⟩
    have geometry : Shared2183.Readout.shift (localHeight k)+4*trim k=92+4*1045 := by
      unfold Shared2183.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2183.Through252.row14
      (tape:=markTape2125) (base:=1039) (stop:=1045) (firstMark:=238) (Z:=207) (lastShift:=92)
      markTape2125_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*238=952 by decide,commonMark2125_lo,commonMark2125_hi,Nat.cast_ofNat,
      show (1045:ℝ)-1039=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2125 1039 1045 952 (trim k-1039):ℝ) ≤ 4493380395279*(trim k-1039:ℕ) := by
      exact_mod_cast extraMark2125 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 14) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 14) :
    (trim k:ℝ)*(∑ i∈Icc 238 ((trim k-1)/4), FineD9.markedBitWords (tables k 207) 0 207 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  by_cases first : k.val=(firstPhysicalHeight (phase k)).val
  · simp only [physicalMarkUpper,ite_eq_left first]
    have actual := firstMarkPrice_sound (phase k)
    dsimp only at actual
    rw [←Fin.ext first] at actual
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast actual) (by positivity)
  by_cases last : k.val=(lastPhysicalHeight (phase k)).val
  · simp only [physicalMarkUpper,ite_eq_right first,ite_eq_left last]
    have actual := lastMarkPrice_sound (phase k)
    dsimp only at actual
    rw [←Fin.ext last] at actual
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast actual) (by positivity)
  · simpa only [physicalMarkUpper,ite_eq_right first,ite_eq_right last] using markEnvelope_sound k

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand2124Through2138
