import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2138Through2153.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2138Through2153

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

def physicalMarkEnvelope (k : Fin 15) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1046)/7
    (1-r)*264604466647047+r*262747871853820+4570905549598*(trim k-1046:ℕ)
  else
    let r := (((trim k):ℝ)-1046)/6
    (1-r)*263193384303547+r*261608855669726+4546607027299*(trim k-1046:ℕ)

private theorem markEnvelope_sound (k : Fin 15) :
    (trim k:ℝ)*(∑ i∈Icc 239 ((trim k-1)/4), FineD9.markedBitWords (tables k 208) 0 208 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1046 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1053 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1046,by omega⟩
    have geometry : Shared2182.Readout.shift (localHeight k)+4*trim k=60+4*1053 := by
      unfold Shared2182.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2182.Through252.row15
      (tape:=markTape2138) (base:=1046) (stop:=1053) (firstMark:=239) (Z:=208) (lastShift:=60)
      markTape2138_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*239=956 by decide,commonMark2138_lo,commonMark2138_hi,Nat.cast_ofNat,
      show (1053:ℝ)-1046=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2138 1046 1053 956 (trim k-1046):ℝ) ≤ 4570905549598*(trim k-1046:ℕ) := by
      exact_mod_cast extraMark2138 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1052 := by unfold localHeight trim at *; omega
    let t : Fin 7 := ⟨trim k-1046,by omega⟩
    have geometry : Shared2183.Readout.shift (localHeight k)+4*trim k=64+4*1052 := by
      unfold Shared2183.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2183.Through252.row15
      (tape:=markTape2139) (base:=1046) (stop:=1052) (firstMark:=239) (Z:=208) (lastShift:=64)
      markTape2139_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*239=956 by decide,commonMark2139_lo,commonMark2139_hi,Nat.cast_ofNat,
      show (1052:ℝ)-1046=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2139 1046 1052 956 (trim k-1046):ℝ) ≤ 4546607027299*(trim k-1046:ℕ) := by
      exact_mod_cast extraMark2139 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 15) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 15) :
    (trim k:ℝ)*(∑ i∈Icc 239 ((trim k-1)/4), FineD9.markedBitWords (tables k 208) 0 208 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2138Through2153
