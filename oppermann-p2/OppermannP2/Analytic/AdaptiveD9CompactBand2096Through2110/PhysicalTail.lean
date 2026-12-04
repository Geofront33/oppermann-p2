import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2096Through2110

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
    let r := (((trim k):ℝ)-1025)/6
    (1-r)*242775522985794+r*241287160089484+4466249281101*(trim k-1025:ℕ)
  else
    let r := (((trim k):ℝ)-1025)/6
    (1-r)*241444706117142+r*239964449955790+4449788936813*(trim k-1025:ℕ)

private theorem markEnvelope_sound (k : Fin 14) :
    (trim k:ℝ)*(∑ i∈Icc 235 ((trim k-1)/4), FineD9.markedBitWords (tables k 204) 0 204 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1025 ≤ trim k := by unfold trim; omega
  have hi : trim k ≤ 1031 := by unfold trim; omega
  let t : Fin 7 := ⟨trim k-1025,by omega⟩
  by_cases even : localHeight k%2=0
  · have geometry : Shared2110.Readout.shift (localHeight k)+4*trim k=4+4*1031 := by
      unfold Shared2110.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2110.Through252.row11
      (tape:=markTape2096) (base:=1025) (stop:=1031) (firstMark:=235) (Z:=204) (lastShift:=4)
      markTape2096_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*235=940 by decide,commonMark2096_lo,commonMark2096_hi,Nat.cast_ofNat,
      show (1031:ℝ)-1025=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2096 1025 1031 940 (trim k-1025):ℝ) ≤ 4466249281101*(trim k-1025:ℕ) := by
      exact_mod_cast extraMark2096 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have geometry : Shared2109.Readout.shift (localHeight k)+4*trim k=0+4*1031 := by
      unfold Shared2109.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2109.Through252.row11
      (tape:=markTape2097) (base:=1025) (stop:=1031) (firstMark:=235) (Z:=204) (lastShift:=0)
      markTape2097_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*235=940 by decide,commonMark2097_lo,commonMark2097_hi,Nat.cast_ofNat,
      show (1031:ℝ)-1025=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2097 1025 1031 940 (trim k-1025):ℝ) ≤ 4449788936813*(trim k-1025:ℕ) := by
      exact_mod_cast extraMark2097 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 14) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 14) :
    (trim k:ℝ)*(∑ i∈Icc 235 ((trim k-1)/4), FineD9.markedBitWords (tables k 204) 0 204 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2096Through2110
