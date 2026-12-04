import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.PhysicalMonotone
import OppermannP2.Analytic.AdaptiveD9BandPhysical
import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.Gross

/-! Two initial cofactor receipts bound the gross term across the band. -/

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

open HalfTable AdaptiveD9BandPhysical
open HalfTable.Packed (read)
open HalfTable.Packed.AdaptiveD9CompactD3

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem rough2008 : scale-read Shared2020.Through252.row3 false 6=8787681645989 := by decide +kernel
private theorem rough2009 : scale-read Shared2021.Through252.row3 false 6=8787740141209 := by decide +kernel

def frozenRough (k : Fin 13) : ℕ := if localHeight k%2=0 then 8787681645989 else 8787740141209

theorem frozenRough_le (k : Fin 13) : frozenRough k ≤ scale-tables k 196 false 0 := by
  have fit := k.isLt
  by_cases even : localHeight k%2=0
  · have shift : Shared2020.Readout.shift (localHeight k) ≤ 24 := by
      unfold Shared2020.Readout.shift AnchoredSeed.offset localHeight
      omega
    have score := panel2020_monotone (v:=196) (by decide) false _ 24 shift (by decide)
    have raw := Nat.sub_le_sub_left score scale
    change scale-read Shared2020.Through252.row3 false 6 ≤ _ at raw
    rw [rough2008] at raw
    simpa only [frozenRough,tables, ite_eq_left even,Nat.add_zero] using raw
  · have shift : Shared2021.Readout.shift (localHeight k) ≤ 24 := by
      unfold Shared2021.Readout.shift AnchoredSeed.offset localHeight at *
      omega
    have score := panel2021_monotone (v:=196) (by decide) false _ 24 shift (by decide)
    have raw := Nat.sub_le_sub_left score scale
    change scale-read Shared2021.Through252.row3 false 6 ≤ _ at raw
    rw [rough2009] at raw
    simpa only [frozenRough,tables, ite_eq_right even,Nat.add_zero] using raw

noncomputable def frozenGrossLower (k : Fin 13) : ℝ :=
  (frozenRough k:ℝ)*(3*trim k-(localHeight k+1):ℕ)-2*trim k

theorem frozen_gross (k : Fin 13) : frozenGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 196 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  have trimPos : 0 < trim k := by unfold trim; omega
  have bound := gross_cleared (B:=scale-tables k 196 false 0) (J:=localHeight k+1)
    (Nat.sub_le ..) trimPos
  have amount : (frozenRough k:ℝ) ≤ (scale-tables k 196 false 0:ℕ) := by exact_mod_cast frozenRough_le k
  have monotone := mul_le_mul_of_nonneg_right amount (Nat.cast_nonneg (α:=ℝ) (3*trim k-(localHeight k+1)))
  unfold frozenGrossLower
  linarith only [bound,monotone]

noncomputable def physicalGrossLower (k : Fin 13) : ℝ :=
  if 11≤k.val then (trim k:ℝ)*grossReceipts[k.val]!
  else frozenGrossLower k

theorem physical_gross (k : Fin 13) : physicalGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 196 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  unfold physicalGrossLower
  split
  · rw [gross_eq k]
  · exact frozen_gross k

#print axioms physical_gross
#print axioms frozenRough_le
#print axioms frozen_gross

end OppermannP2.AdaptiveD9CompactBand2008Through2021
