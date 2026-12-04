import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2168Through2183.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2168Through2183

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
    let r := (((trim k):ℝ)-1061)/7
    (1-r)*278045643710691+r*276120174097962+4627095462538*(trim k-1061:ℕ)
  else
    let r := (((trim k):ℝ)-1061)/6
    (1-r)*276586336687709+r*274942907391105+4603248577863*(trim k-1061:ℕ)

private theorem markEnvelope_sound (k : Fin 15) :
    (trim k:ℝ)*(∑ i∈Icc 242 ((trim k-1)/4), FineD9.markedBitWords (tables k 211) 0 211 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1061 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1068 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1061,by omega⟩
    have geometry : Shared2182.Readout.shift (localHeight k)+4*trim k=0+4*1068 := by
      unfold Shared2182.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2182.Through252.row18
      (tape:=markTape2168) (base:=1061) (stop:=1068) (firstMark:=242) (Z:=211) (lastShift:=0)
      markTape2168_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*242=968 by decide,commonMark2168_lo,commonMark2168_hi,Nat.cast_ofNat,
      show (1068:ℝ)-1061=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2168 1061 1068 968 (trim k-1061):ℝ) ≤ 4627095462538*(trim k-1061:ℕ) := by
      exact_mod_cast extraMark2168 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1067 := by unfold localHeight trim at *; omega
    let t : Fin 7 := ⟨trim k-1061,by omega⟩
    have geometry : Shared2183.Readout.shift (localHeight k)+4*trim k=4+4*1067 := by
      unfold Shared2183.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2183.Through252.row18
      (tape:=markTape2169) (base:=1061) (stop:=1067) (firstMark:=242) (Z:=211) (lastShift:=4)
      markTape2169_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*242=968 by decide,commonMark2169_lo,commonMark2169_hi,Nat.cast_ofNat,
      show (1067:ℝ)-1061=6 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2169 1061 1067 968 (trim k-1061):ℝ) ≤ 4603248577863*(trim k-1061:ℕ) := by
      exact_mod_cast extraMark2169 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 15) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 15) :
    (trim k:ℝ)*(∑ i∈Icc 242 ((trim k-1)/4), FineD9.markedBitWords (tables k 211) 0 211 (trim k) i:ℕ) ≤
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
end OppermannP2.AdaptiveD9CompactBand2168Through2183
