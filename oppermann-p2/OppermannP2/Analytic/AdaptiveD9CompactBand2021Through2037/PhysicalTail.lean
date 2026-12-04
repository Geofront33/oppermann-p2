import OppermannP2.Analytic.AdaptiveD9CompactBand2021Through2037.PhysicalMarkArithmetic
import OppermannP2.Analytic.AdaptiveD9BandTailChord

/-! The two checked tail tapes cover all thirteen physical marking sums. -/

namespace OppermannP2.AdaptiveD9CompactBand2021Through2037

open Finset HalfTable
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxRecDepth 12000

noncomputable section

private theorem common_word (tape base stop cut y : ℕ) :
    AdaptiveD9BandPhysical.commonMarkWord tape base stop cut y=commonMarkWord tape base stop cut y := rfl

private theorem extra_word (tape base stop cut steps : ℕ) :
    AdaptiveD9BandPhysical.extraMarkWord tape base stop cut steps=extraMarkWord tape base stop cut steps := rfl

def physicalMarkUpper (k : Fin 16) : ℝ :=
  if localHeight k%2=0 then
    let r := (((trim k):ℝ)-989)/7
    (1-r)*246157334335864+r*244331568320624+4526504981562*(trim k-989:ℕ)
  else
    let r := (((trim k):ℝ)-989)/7
    (1-r)*247522985564367+r*245687153491496+4543380374432*(trim k-989:ℕ)

theorem physical_mark_tail (k : Fin 16) :
    (trim k:ℝ)*(∑ i∈Icc 226 ((trim k-1)/4), FineD9.markedBitWords (tables k 197) 0 197 (trim k) i:ℕ) ≤
      physicalMarkUpper k := by
  have fit := k.isLt
  have lo : 989 ≤ trim k := by unfold trim; omega
  by_cases even : localHeight k%2=0
  · have hi : trim k ≤ 996 := by unfold trim; omega
    let t : Fin 8 := ⟨trim k-989,by omega⟩
    have geometry : Shared2036.Readout.shift (localHeight k)+4*trim k=0+4*996 := by
      unfold Shared2036.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2036.Through252.row4
      (tape:=markTape2022) (base:=989) (stop:=996) (firstMark:=226) (Z:=197) (lastShift:=0)
      markTape2022_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*226=904 by decide,commonMark2022_lo,commonMark2022_hi,Nat.cast_ofNat,
      show (996:ℝ)-989=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2022 989 996 904 (trim k-989):ℝ) ≤ 4526504981562*(trim k-989:ℕ) := by
      exact_mod_cast extraMark2022 t
    rw [physicalMarkUpper,ite_eq_left even,tables,ite_eq_left even]
    exact fromTape.trans (add_le_add (le_refl _) extra)
  · have hi : trim k ≤ 996 := by unfold trim; omega
    let t : Fin 8 := ⟨trim k-989,by omega⟩
    have geometry : Shared2037.Readout.shift (localHeight k)+4*trim k=4+4*996 := by
      unfold Shared2037.Readout.shift AnchoredSeed.offset localHeight trim at *
      omega
    have fromTape := AdaptiveD9BandPhysical.physical_mark_of_tape Shared2037.Through252.row4
      (tape:=markTape2021) (base:=989) (stop:=996) (firstMark:=226) (Z:=197) (lastShift:=4)
      markTape2021_read (by decide) geometry (by decide) (by decide) (by decide) (by decide) lo hi
    simp only [common_word,extra_word,show 4*226=904 by decide,commonMark2021_lo,commonMark2021_hi,Nat.cast_ofNat,
      show (996:ℝ)-989=7 by norm_num] at fromTape
    have extra : (extraMarkWord markTape2021 989 996 904 (trim k-989):ℝ) ≤ 4543380374432*(trim k-989:ℕ) := by
      exact_mod_cast extraMark2021 t
    rw [physicalMarkUpper,ite_eq_right even,tables,ite_eq_right even]
    exact fromTape.trans (add_le_add (le_refl _) extra)

#print axioms physical_mark_tail

end
end OppermannP2.AdaptiveD9CompactBand2021Through2037
