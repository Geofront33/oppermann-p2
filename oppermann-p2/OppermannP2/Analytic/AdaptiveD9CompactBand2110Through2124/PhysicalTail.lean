import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2110Through2124.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2110Through2124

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
    let r := (((trim k):ℝ)-1032)/6
    (1-r)*238992832356565+r*237538963659865+4454243838681*(trim k-1032:ℕ)
  else
    let r := (((trim k):ℝ)-1032)/6
    (1-r)*237675161418606+r*236229258708245+4437699301727*(trim k-1032:ℕ)

private theorem markEnvelope_sound (k : Fin 14) :
    (trim k:ℝ)*(∑ i∈Icc 237 ((trim k-1)/4), FineD9.markedBitWords (tables k 206) 0 206 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1032 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1038 := by unfold localHeight trim at *; omega
    let t : Fin 7 := ⟨trim k-1032,by omega⟩
    have geometry : Shared2182.Readout.shift (localHeight k)+4*trim k=120+4*1038 := by
      unfold Shared2182.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2182.Through252.row13
      (tape:=markTape2110) (base:=1032) (stop:=1038) (firstMark:=237) (Z:=206) (lastShift:=120)
      markTape2110_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*237=948 by decide,commonMark2110_lo,commonMark2110_hi,Nat.cast_ofNat,
      show (1038:ℝ)-1032=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2110 1032 1038 948 (trim k-1032):ℝ) ≤ 4454243838681*(trim k-1032:ℕ) := by
      exact_mod_cast extraMark2110 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1038 := by unfold localHeight trim at *; omega
    let t : Fin 7 := ⟨trim k-1032,by omega⟩
    have geometry : Shared2183.Readout.shift (localHeight k)+4*trim k=120+4*1038 := by
      unfold Shared2183.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2183.Through252.row13
      (tape:=markTape2111) (base:=1032) (stop:=1038) (firstMark:=237) (Z:=206) (lastShift:=120)
      markTape2111_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*237=948 by decide,commonMark2111_lo,commonMark2111_hi,Nat.cast_ofNat,
      show (1038:ℝ)-1032=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2111 1032 1038 948 (trim k-1032):ℝ) ≤ 4437699301727*(trim k-1032:ℕ) := by
      exact_mod_cast extraMark2111 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 14) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 14) :
    (trim k:ℝ)*(∑ i∈Icc 237 ((trim k-1)/4), FineD9.markedBitWords (tables k 206) 0 206 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2110Through2124
