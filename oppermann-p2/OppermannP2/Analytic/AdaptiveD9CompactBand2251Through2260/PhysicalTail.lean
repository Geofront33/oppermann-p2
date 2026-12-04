import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2251Through2260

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

def physicalMarkEnvelope (k : Fin 9) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1100)/3
    (1-r)*225797310633298+r*225154347831792+4451960550382*(trim k-1100:ℕ)
  else
    let r := (((trim k):ℝ)-1100)/4
    (1-r)*227025931844155+r*226164824875330+4479178401932*(trim k-1100:ℕ)

private theorem markEnvelope_sound (k : Fin 9) :
    (trim k:ℝ)*(∑ i∈Icc 255 ((trim k-1)/4), FineD9.markedBitWords (tables k 232) 0 232 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1100 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1103 := by unfold localHeight trim at *; omega
    let t : Fin 4 := ⟨trim k-1100,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=204+4*1103 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row39
      (tape:=markTape2252) (base:=1100) (stop:=1103) (firstMark:=255) (Z:=232) (lastShift:=204)
      markTape2252_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*255=1020 by decide,commonMark2252_lo,commonMark2252_hi,Nat.cast_ofNat,
      show (1103:ℝ)-1100=3 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2252 1100 1103 1020 (trim k-1100):ℝ) ≤ 4451960550382*(trim k-1100:ℕ) := by
      exact_mod_cast extraMark2252 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1104 := by unfold localHeight trim at *; omega
    let t : Fin 5 := ⟨trim k-1100,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=200+4*1104 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row39
      (tape:=markTape2251) (base:=1100) (stop:=1104) (firstMark:=255) (Z:=232) (lastShift:=200)
      markTape2251_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*255=1020 by decide,commonMark2251_lo,commonMark2251_hi,Nat.cast_ofNat,
      show (1104:ℝ)-1100=4 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2251 1100 1104 1020 (trim k-1100):ℝ) ≤ 4479178401932*(trim k-1100:ℕ) := by
      exact_mod_cast extraMark2251 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 9) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 9) :
    (trim k:ℝ)*(∑ i∈Icc 255 ((trim k-1)/4), FineD9.markedBitWords (tables k 232) 0 232 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2251Through2260
