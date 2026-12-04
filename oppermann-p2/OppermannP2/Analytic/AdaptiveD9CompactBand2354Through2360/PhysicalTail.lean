import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2354Through2360.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2354Through2360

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

def physicalMarkEnvelope (k : Fin 6) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1150)/2
    (1-r)*266178562241581+r*265693006486091+4601439332931*(trim k-1150:ℕ)
  else
    let r := (((trim k):ℝ)-1150)/2
    (1-r)*264829719371128+r*264346609840443+4585157177850*(trim k-1150:ℕ)

private theorem markEnvelope_sound (k : Fin 6) :
    (trim k:ℝ)*(∑ i∈Icc 265 ((trim k-1)/4), FineD9.markedBitWords (tables k 241) 0 241 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1150 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1152 := by unfold localHeight trim at *; omega
    let t : Fin 3 := ⟨trim k-1150,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=4+4*1152 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row48
      (tape:=markTape2354) (base:=1150) (stop:=1152) (firstMark:=265) (Z:=241) (lastShift:=4)
      markTape2354_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*265=1060 by decide,commonMark2354_lo,commonMark2354_hi,Nat.cast_ofNat,
      show (1152:ℝ)-1150=2 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2354 1150 1152 1060 (trim k-1150):ℝ) ≤ 4601439332931*(trim k-1150:ℕ) := by
      exact_mod_cast extraMark2354 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1152 := by unfold localHeight trim at *; omega
    let t : Fin 3 := ⟨trim k-1150,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=0+4*1152 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row48
      (tape:=markTape2355) (base:=1150) (stop:=1152) (firstMark:=265) (Z:=241) (lastShift:=0)
      markTape2355_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*265=1060 by decide,commonMark2355_lo,commonMark2355_hi,Nat.cast_ofNat,
      show (1152:ℝ)-1150=2 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2355 1150 1152 1060 (trim k-1150):ℝ) ≤ 4585157177850*(trim k-1150:ℕ) := by
      exact_mod_cast extraMark2355 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 6) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 6) :
    (trim k:ℝ)*(∑ i∈Icc 265 ((trim k-1)/4), FineD9.markedBitWords (tables k 241) 0 241 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2354Through2360
