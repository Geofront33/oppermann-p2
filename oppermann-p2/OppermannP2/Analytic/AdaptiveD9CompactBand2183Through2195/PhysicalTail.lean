import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2183Through2195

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

def physicalMarkEnvelope (k : Fin 12) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1068)/5
    (1-r)*271304020774073+r*269969340194532+4569030425575*(trim k-1068:ℕ)
  else
    let r := (((trim k):ℝ)-1068)/5
    (1-r)*272719691685593+r*271378091498080+4585198892997*(trim k-1068:ℕ)

private theorem markEnvelope_sound (k : Fin 12) :
    (trim k:ℝ)*(∑ i∈Icc 244 ((trim k-1)/4), FineD9.markedBitWords (tables k 213) 0 213 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1068 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1073 := by unfold localHeight trim at *; omega
    let t : Fin 6 := ⟨trim k-1068,by omega⟩
    have geometry : Shared2196.Readout.shift (localHeight k)+4*trim k=4+4*1073 := by
      unfold Shared2196.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2196.Through252.row20
      (tape:=markTape2184) (base:=1068) (stop:=1073) (firstMark:=244) (Z:=213) (lastShift:=4)
      markTape2184_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*244=976 by decide,commonMark2184_lo,commonMark2184_hi,Nat.cast_ofNat,
      show (1073:ℝ)-1068=5 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2184 1068 1073 976 (trim k-1068):ℝ) ≤ 4569030425575*(trim k-1068:ℕ) := by
      exact_mod_cast extraMark2184 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1073 := by unfold localHeight trim at *; omega
    let t : Fin 6 := ⟨trim k-1068,by omega⟩
    have geometry : Shared2195.Readout.shift (localHeight k)+4*trim k=4+4*1073 := by
      unfold Shared2195.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2195.Through252.row20
      (tape:=markTape2183) (base:=1068) (stop:=1073) (firstMark:=244) (Z:=213) (lastShift:=4)
      markTape2183_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*244=976 by decide,commonMark2183_lo,commonMark2183_hi,Nat.cast_ofNat,
      show (1073:ℝ)-1068=5 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2183 1068 1073 976 (trim k-1068):ℝ) ≤ 4585198892997*(trim k-1068:ℕ) := by
      exact_mod_cast extraMark2183 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 12) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 12) :
    (trim k:ℝ)*(∑ i∈Icc 244 ((trim k-1)/4), FineD9.markedBitWords (tables k 213) 0 213 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2183Through2195
