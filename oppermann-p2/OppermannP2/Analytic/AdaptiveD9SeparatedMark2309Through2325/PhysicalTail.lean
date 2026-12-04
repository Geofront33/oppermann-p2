import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.PaidReceipts
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all fourteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9SeparatedMark2309Through2325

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

def physicalMarkEnvelope (k : Fin 16) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-1126)/7
    (1-r)*194266091557380+r*193015140155178+4260553485999*(trim k-1126:ℕ)
  else
    let r := (((trim k):ℝ)-1126)/7
    (1-r)*195322921060780+r*194065193224084+4276875907535*(trim k-1126:ℕ)

private theorem markEnvelope_sound (k : Fin 16) :
    (trim k:ℝ)*(∑ i∈Icc 263 ((trim k-1)/4), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i:ℕ) ≤
      physicalMarkEnvelope k := by
  have fit := k.isLt
  have lo : 1126 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 1133 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1126,by omega⟩
    have geometry : Shared2360.Readout.shift (localHeight k)+4*trim k=72+4*1133 := by
      unfold Shared2360.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2360.Through252.row46
      (tape:=markTape2310) (base:=1126) (stop:=1133) (firstMark:=263) (Z:=239) (lastShift:=72)
      markTape2310_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*263=1052 by decide,commonMark2310_lo,commonMark2310_hi,Nat.cast_ofNat,
      show (1133:ℝ)-1126=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2310 1126 1133 1052 (trim k-1126):ℝ) ≤ 4260553485999*(trim k-1126:ℕ) := by
      exact_mod_cast extraMark2310 t
    rw [physicalMarkEnvelope,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 1133 := by unfold localHeight trim at *; omega
    let t : Fin 8 := ⟨trim k-1126,by omega⟩
    have geometry : Shared2359.Readout.shift (localHeight k)+4*trim k=72+4*1133 := by
      unfold Shared2359.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2359.Through252.row46
      (tape:=markTape2309) (base:=1126) (stop:=1133) (firstMark:=263) (Z:=239) (lastShift:=72)
      markTape2309_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*263=1052 by decide,commonMark2309_lo,commonMark2309_hi,Nat.cast_ofNat,
      show (1133:ℝ)-1126=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2309 1126 1133 1052 (trim k-1126):ℝ) ≤ 4276875907535*(trim k-1126:ℕ) := by
      exact_mod_cast extraMark2309 t
    rw [physicalMarkEnvelope,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

def physicalMarkUpper (k : Fin 16) : ℝ :=
  let p := phase k
  if k.val=(firstPhysicalHeight p).val then (trim k:ℝ)*firstMarkPrice p
  else if k.val=(lastPhysicalHeight p).val then (trim k:ℝ)*lastMarkPrice p
  else physicalMarkEnvelope k

attribute [local irreducible] tables FineD9.markedBitWords

theorem physical_mark_tail (k : Fin 16) :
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
end OppermannP2.AdaptiveD9SeparatedMark2309Through2325
