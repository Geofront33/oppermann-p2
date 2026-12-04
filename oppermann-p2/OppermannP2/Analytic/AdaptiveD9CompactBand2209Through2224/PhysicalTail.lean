import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2209Through2224.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2209Through2224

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
    let r := (((trim k):ℝ)-1081)/6
    (1-r)*330767354414888+r*328826392368880+4811075319264*(trim k-1081:ℕ)
  else
    let r := (((trim k):ℝ)-1081)/7
    (1-r)*332386697989910+r*330113468389639+4833263083477*(trim k-1081:ℕ)

private theorem markEnvelope_sound (k : Fin 15) :
    (trim k:ℝ)*(∑ i∈Icc 244 ((trim k-1)/4), FineD9.markedBitWords (tables k 215) 0 215 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1081 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1087 := by unfold localHeight trim at *; omega
    let t : Fin 7 := ⟨trim k-1081,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=276+4*1087 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row22
      (tape:=markTape2210) (base:=1081) (stop:=1087) (firstMark:=244) (Z:=215) (lastShift:=276)
      markTape2210_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*244=976 by decide,commonMark2210_lo,commonMark2210_hi,Nat.cast_ofNat,
      show (1087:ℝ)-1081=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2210 1081 1087 976 (trim k-1081):ℝ) ≤ 4811075319264*(trim k-1081:ℕ) := by
      exact_mod_cast extraMark2210 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1088 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1081,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=272+4*1088 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row22
      (tape:=markTape2209) (base:=1081) (stop:=1088) (firstMark:=244) (Z:=215) (lastShift:=272)
      markTape2209_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*244=976 by decide,commonMark2209_lo,commonMark2209_hi,Nat.cast_ofNat,
      show (1088:ℝ)-1081=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2209 1081 1088 976 (trim k-1081):ℝ) ≤ 4833263083477*(trim k-1081:ℕ) := by
      exact_mod_cast extraMark2209 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 15) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 15) :
    (trim k:ℝ)*(∑ i∈Icc 244 ((trim k-1)/4), FineD9.markedBitWords (tables k 215) 0 215 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2209Through2224
