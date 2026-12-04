import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2233Through2251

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

def physicalMarkEnvelope (k : Fin 18) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1091)/8
    (1-r)*222338825323680+r*220645085167202+4498054850280*(trim k-1091:ℕ)
  else
    let r := (((trim k):ℝ)-1091)/8
    (1-r)*223555438776054+r*221852475963462+4515009696696*(trim k-1091:ℕ)

private theorem markEnvelope_sound (k : Fin 18) :
    (trim k:ℝ)*(∑ i∈Icc 253 ((trim k-1)/4), FineD9.markedBitWords (tables k 231) 0 231 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1091 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1099 := by unfold localHeight trim at *; omega
    let t : Fin 9 := ⟨trim k-1091,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=220+4*1099 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row38
      (tape:=markTape2234) (base:=1091) (stop:=1099) (firstMark:=253) (Z:=231) (lastShift:=220)
      markTape2234_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*253=1012 by decide,commonMark2234_lo,commonMark2234_hi,Nat.cast_ofNat,
      show (1099:ℝ)-1091=8 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2234 1091 1099 1012 (trim k-1091):ℝ) ≤ 4498054850280*(trim k-1091:ℕ) := by
      exact_mod_cast extraMark2234 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1099 := by unfold localHeight trim at *; omega
    let t : Fin 9 := ⟨trim k-1091,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=220+4*1099 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row38
      (tape:=markTape2233) (base:=1091) (stop:=1099) (firstMark:=253) (Z:=231) (lastShift:=220)
      markTape2233_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*253=1012 by decide,commonMark2233_lo,commonMark2233_hi,Nat.cast_ofNat,
      show (1099:ℝ)-1091=8 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2233 1091 1099 1012 (trim k-1091):ℝ) ≤ 4515009696696*(trim k-1091:ℕ) := by
      exact_mod_cast extraMark2233 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 18) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 18) :
    (trim k:ℝ)*(∑ i∈Icc 253 ((trim k-1)/4), FineD9.markedBitWords (tables k 231) 0 231 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2233Through2251
