import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9SharedMark2325Through2335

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

def physicalMarkEnvelope (k : Fin 10) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1134)/4
    (1-r)*226894802703367+r*226059978095061+4399482327648*(trim k-1134:ℕ)
  else
    let r := (((trim k):ℝ)-1134)/4
    (1-r)*228073895335171+r*227234753857563+4415669537131*(trim k-1134:ℕ)

private theorem markEnvelope_sound (k : Fin 10) :
    (trim k:ℝ)*(∑ i∈Icc 263 ((trim k-1)/4), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1134 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1138 := by unfold localHeight trim at *; omega
    let t : Fin 5 := ⟨trim k-1134,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=52+4*1138 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row46
      (tape:=markTape2326) (base:=1134) (stop:=1138) (firstMark:=263) (Z:=239) (lastShift:=52)
      markTape2326_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*263=1052 by decide,commonMark2326_lo,commonMark2326_hi,Nat.cast_ofNat,
      show (1138:ℝ)-1134=4 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2326 1134 1138 1052 (trim k-1134):ℝ) ≤ 4399482327648*(trim k-1134:ℕ) := by
      exact_mod_cast extraMark2326 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1138 := by unfold localHeight trim at *; omega
    let t : Fin 5 := ⟨trim k-1134,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=52+4*1138 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row46
      (tape:=markTape2325) (base:=1134) (stop:=1138) (firstMark:=263) (Z:=239) (lastShift:=52)
      markTape2325_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*263=1052 by decide,commonMark2325_lo,commonMark2325_hi,Nat.cast_ofNat,
      show (1138:ℝ)-1134=4 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2325 1134 1138 1052 (trim k-1134):ℝ) ≤ 4415669537131*(trim k-1134:ℕ) := by
      exact_mod_cast extraMark2325 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 10) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 10) :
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
end OppermannP2.AdaptiveD9SharedMark2325Through2335
