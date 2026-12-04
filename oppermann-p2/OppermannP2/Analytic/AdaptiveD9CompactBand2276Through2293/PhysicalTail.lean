import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2276Through2293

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

def physicalMarkEnvelope (k : Fin 17) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1112)/8
    (1-r)*260118825509550+r*258166112030177+4654634933705*(trim k-1112:ℕ)
  else
    let r := (((trim k):ℝ)-1112)/7
    (1-r)*258770656060195+r*257069236945944+4629498161976*(trim k-1112:ℕ)

private theorem markEnvelope_sound (k : Fin 17) :
    (trim k:ℝ)*(∑ i∈Icc 256 ((trim k-1)/4), FineD9.markedBitWords (tables k 233) 0 233 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1112 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1120 := by unfold localHeight trim at *; omega
    let t : Fin 9 := ⟨trim k-1112,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=136+4*1120 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row40
      (tape:=markTape2276) (base:=1112) (stop:=1120) (firstMark:=256) (Z:=233) (lastShift:=136)
      markTape2276_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*256=1024 by decide,commonMark2276_lo,commonMark2276_hi,Nat.cast_ofNat,
      show (1120:ℝ)-1112=8 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2276 1112 1120 1024 (trim k-1112):ℝ) ≤ 4654634933705*(trim k-1112:ℕ) := by
      exact_mod_cast extraMark2276 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1119 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1112,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=136+4*1119 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row40
      (tape:=markTape2277) (base:=1112) (stop:=1119) (firstMark:=256) (Z:=233) (lastShift:=136)
      markTape2277_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*256=1024 by decide,commonMark2277_lo,commonMark2277_hi,Nat.cast_ofNat,
      show (1119:ℝ)-1112=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2277 1112 1119 1024 (trim k-1112):ℝ) ≤ 4629498161976*(trim k-1112:ℕ) := by
      exact_mod_cast extraMark2277 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 17) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 17) :
    (trim k:ℝ)*(∑ i∈Icc 256 ((trim k-1)/4), FineD9.markedBitWords (tables k 233) 0 233 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2276Through2293
