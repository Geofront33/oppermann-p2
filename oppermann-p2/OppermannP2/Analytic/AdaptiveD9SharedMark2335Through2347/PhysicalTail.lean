import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9SharedMark2335Through2347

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
    let r := (((trim k):ℝ)-1139)/5
    (1-r)*247856212660206+r*246719355580076+4505843703920*(trim k-1139:ℕ)
  else
    let r := (((trim k):ℝ)-1139)/5
    (1-r)*249110559655813+r*247967979989266+4521788470961*(trim k-1139:ℕ)

private theorem markEnvelope_sound (k : Fin 12) :
    (trim k:ℝ)*(∑ i∈Icc 263 ((trim k-1)/4), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1139 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1144 := by unfold localHeight trim at *; omega
    let t : Fin 6 := ⟨trim k-1139,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=28+4*1144 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row46
      (tape:=markTape2336) (base:=1139) (stop:=1144) (firstMark:=263) (Z:=239) (lastShift:=28)
      markTape2336_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*263=1052 by decide,commonMark2336_lo,commonMark2336_hi,Nat.cast_ofNat,
      show (1144:ℝ)-1139=5 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2336 1139 1144 1052 (trim k-1139):ℝ) ≤ 4505843703920*(trim k-1139:ℕ) := by
      exact_mod_cast extraMark2336 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1144 := by unfold localHeight trim at *; omega
    let t : Fin 6 := ⟨trim k-1139,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=28+4*1144 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row46
      (tape:=markTape2335) (base:=1139) (stop:=1144) (firstMark:=263) (Z:=239) (lastShift:=28)
      markTape2335_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*263=1052 by decide,commonMark2335_lo,commonMark2335_hi,Nat.cast_ofNat,
      show (1144:ℝ)-1139=5 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2335 1139 1144 1052 (trim k-1139):ℝ) ≤ 4521788470961*(trim k-1139:ℕ) := by
      exact_mod_cast extraMark2335 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 12) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 12) :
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
end OppermannP2.AdaptiveD9SharedMark2335Through2347
