import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PhysicalMonotone
import OppermannP2.Analytic.AdaptiveD9BandPhysical

/-! Two initial cofactor receipts bound the gross term across the band. -/

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

open HalfTable AdaptiveD9BandPhysical
open HalfTable.Packed (read)
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem rough2000 : scale-read Shared2008.Through252.row1 false 4=8788416462657 := by decide +kernel
private theorem rough2001 : scale-read Shared2007.Through252.row1 false 3=8788470623058 := by decide +kernel

def frozenRough (k : Fin 8) : ℕ := if localHeight k%2=0 then 8788416462657 else 8788470623058

theorem frozenRough_le (k : Fin 8) : frozenRough k ≤ scale-tables k 194 false 0 := by
  have fit := k.isLt
  by_cases even : localHeight k%2=0
  · have shift : Shared2008.Readout.shift (localHeight k) ≤ 16 := by
      unfold Shared2008.Readout.shift AnchoredSeed.offset localHeight
      omega
    have score := panel2008_monotone (v:=194) (by decide) false _ 16 shift (by decide)
    have raw := Nat.sub_le_sub_left score scale
    change scale-read Shared2008.Through252.row1 false 4 ≤ _ at raw
    rw [rough2000] at raw
    simpa only [frozenRough,tables, ite_eq_left even,Nat.add_zero] using raw
  · have shift : Shared2007.Readout.shift (localHeight k) ≤ 12 := by
      unfold Shared2007.Readout.shift AnchoredSeed.offset localHeight at *
      omega
    have score := panel2007_monotone (v:=194) (by decide) false _ 12 shift (by decide)
    have raw := Nat.sub_le_sub_left score scale
    change scale-read Shared2007.Through252.row1 false 3 ≤ _ at raw
    rw [rough2001] at raw
    simpa only [frozenRough,tables, ite_eq_right even,Nat.add_zero] using raw

noncomputable def physicalGrossLower (k : Fin 8) : ℝ :=
  (frozenRough k:ℝ)*(3*trim k-(localHeight k+1):ℕ)-2*trim k

theorem physical_gross (k : Fin 8) : physicalGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 194 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  have trimPos : 0 < trim k := by unfold trim; omega
  have bound := gross_cleared (B:=scale-tables k 194 false 0) (J:=localHeight k+1)
    (Nat.sub_le ..) trimPos
  have amount : (frozenRough k:ℝ) ≤ (scale-tables k 194 false 0:ℕ) := by exact_mod_cast frozenRough_le k
  have monotone := mul_le_mul_of_nonneg_right amount (Nat.cast_nonneg (α:=ℝ) (3*trim k-(localHeight k+1)))
  unfold physicalGrossLower
  linarith only [bound,monotone]

#print axioms frozenRough_le
#print axioms physical_gross

end OppermannP2.AdaptiveD9CompactBand2000Through2008
