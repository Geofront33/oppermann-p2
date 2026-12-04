import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2224Through2233.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2224Through2233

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

def physicalMarkEnvelope (k : Fin 9) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1089)/4
    (1-r)*370131059351087+r*368684862486144+4931580860004*(trim k-1089:ℕ)
  else
    let r := (((trim k):ℝ)-1089)/3
    (1-r)*368367532099770+r*367286948519157+4910176896656*(trim k-1089:ℕ)

private theorem markEnvelope_sound (k : Fin 9) :
    (trim k:ℝ)*(∑ i∈Icc 244 ((trim k-1)/4), FineD9.markedBitWords (tables k 215) 0 215 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1089 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1093 := by unfold localHeight trim at *; omega
    let t : Fin 5 := ⟨trim k-1089,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=256+4*1093 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row22
      (tape:=markTape2224) (base:=1089) (stop:=1093) (firstMark:=244) (Z:=215) (lastShift:=256)
      markTape2224_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*244=976 by decide,commonMark2224_lo,commonMark2224_hi,Nat.cast_ofNat,
      show (1093:ℝ)-1089=4 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2224 1089 1093 976 (trim k-1089):ℝ) ≤ 4931580860004*(trim k-1089:ℕ) := by
      exact_mod_cast extraMark2224 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1092 := by unfold localHeight trim at *; omega
    let t : Fin 4 := ⟨trim k-1089,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=256+4*1092 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row22
      (tape:=markTape2225) (base:=1089) (stop:=1092) (firstMark:=244) (Z:=215) (lastShift:=256)
      markTape2225_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*244=976 by decide,commonMark2225_lo,commonMark2225_hi,Nat.cast_ofNat,
      show (1092:ℝ)-1089=3 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2225 1089 1092 976 (trim k-1089):ℝ) ≤ 4910176896656*(trim k-1089:ℕ) := by
      exact_mod_cast extraMark2225 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 9) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 9) :
    (trim k:ℝ)*(∑ i∈Icc 244 ((trim k-1)/4), FineD9.markedBitWords (tables k 215) 0 215 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2224Through2233
