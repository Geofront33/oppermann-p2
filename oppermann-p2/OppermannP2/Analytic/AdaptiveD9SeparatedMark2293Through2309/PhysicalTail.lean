import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9SeparatedMark2293Through2309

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

def physicalMarkEnvelope (k : Fin 16) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1118)/7
    (1-r)*162923923625876+r*161871832089355+4069186463451*(trim k-1118:ℕ)
  else
    let r := (((trim k):ℝ)-1118)/7
    (1-r)*163855435708930+r*162797350400862+4085776044973*(trim k-1118:ℕ)

private theorem markEnvelope_sound (k : Fin 16) :
    (trim k:ℝ)*(∑ i∈Icc 263 ((trim k-1)/4), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1118 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1125 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1118,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=104+4*1125 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row46
      (tape:=markTape2294) (base:=1118) (stop:=1125) (firstMark:=263) (Z:=239) (lastShift:=104)
      markTape2294_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*263=1052 by decide,commonMark2294_lo,commonMark2294_hi,Nat.cast_ofNat,
      show (1125:ℝ)-1118=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2294 1118 1125 1052 (trim k-1118):ℝ) ≤ 4069186463451*(trim k-1118:ℕ) := by
      exact_mod_cast extraMark2294 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1125 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1118,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=104+4*1125 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row46
      (tape:=markTape2293) (base:=1118) (stop:=1125) (firstMark:=263) (Z:=239) (lastShift:=104)
      markTape2293_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*263=1052 by decide,commonMark2293_lo,commonMark2293_hi,Nat.cast_ofNat,
      show (1125:ℝ)-1118=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2293 1118 1125 1052 (trim k-1118):ℝ) ≤ 4085776044973*(trim k-1118:ℕ) := by
      exact_mod_cast extraMark2293 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 16) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 16) :
    (trim k:ℝ)*(∑ i∈Icc 263 ((trim k-1)/4), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9SeparatedMark2293Through2309
