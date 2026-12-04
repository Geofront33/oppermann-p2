import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2153Through2168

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
    let r := (((trim k):ℝ)-1053)/6
    (1-r)*257996493148784+r*256454970643121+4519507139216*(trim k-1053:ℕ)
  else
    let r := (((trim k):ℝ)-1053)/7
    (1-r)*259363989516363+r*257557874164299+4543933345949*(trim k-1053:ℕ)

private theorem markEnvelope_sound (k : Fin 15) :
    (trim k:ℝ)*(∑ i∈Icc 241 ((trim k-1)/4), FineD9.markedBitWords (tables k 210) 0 210 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1053 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1059 := by unfold localHeight trim at *; omega
    let t : Fin 7 := ⟨trim k-1053,by omega⟩
    have geometry : Shared2182.Readout.shift (localHeight k)+4*trim k=32+4*1059 := by
      unfold Shared2182.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2182.Through252.row17
      (tape:=markTape2154) (base:=1053) (stop:=1059) (firstMark:=241) (Z:=210) (lastShift:=32)
      markTape2154_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*241=964 by decide,commonMark2154_lo,commonMark2154_hi,Nat.cast_ofNat,
      show (1059:ℝ)-1053=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2154 1053 1059 964 (trim k-1053):ℝ) ≤ 4519507139216*(trim k-1053:ℕ) := by
      exact_mod_cast extraMark2154 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1060 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1053,by omega⟩
    have geometry : Shared2183.Readout.shift (localHeight k)+4*trim k=32+4*1060 := by
      unfold Shared2183.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2183.Through252.row17
      (tape:=markTape2153) (base:=1053) (stop:=1060) (firstMark:=241) (Z:=210) (lastShift:=32)
      markTape2153_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*241=964 by decide,commonMark2153_lo,commonMark2153_hi,Nat.cast_ofNat,
      show (1060:ℝ)-1053=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2153 1053 1060 964 (trim k-1053):ℝ) ≤ 4543933345949*(trim k-1053:ℕ) := by
      exact_mod_cast extraMark2153 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 15) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 15) :
    (trim k:ℝ)*(∑ i∈Icc 241 ((trim k-1)/4), FineD9.markedBitWords (tables k 210) 0 210 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2153Through2168
