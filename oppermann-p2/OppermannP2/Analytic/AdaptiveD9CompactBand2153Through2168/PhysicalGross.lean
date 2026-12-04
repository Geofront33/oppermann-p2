import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.GrossSteps
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.Prices

/-! The checked slopes bound the initial sieve income between the endpoints.
The first and last height on each parity use their exact gross receipts. -/

namespace OppermannP2.AdaptiveD9CompactBand2153Through2168

open HalfTable (scale)

noncomputable section

open HalfTable.Packed.AdaptiveD9CompactD3

def endpointGrossReceipts : Array ℕ := #[8387020468601,8378727749088,8387505495537,8379219943533,8387988516887,8379710126273,8388469549390,8380198314027,8388948609695,8380684523388,8389425714291,8381168770769,8389900879443,8381651072379,8390374121303]

private theorem gross_at_endpoint (k : Fin 15) (edge : k.val<2 ∨ 13≤k.val) :
    (scale-tables k 210 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale=endpointGrossReceipts[k.val]! := by
  fin_cases k
  · decide +kernel
  · decide +kernel
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · norm_num at edge
  · decide +kernel
  · decide +kernel

attribute [local irreducible] Shared2182.Through252.tables Shared2183.Through252.tables
  panelRough FineD9.initialWord endpointGrossReceipts tables

def growingGrossLower (k : Fin 15) : ℝ :=
  let first := if k.val%2=0 then 8787594580535 else 8787649720907
  let step := if k.val%2=0 then 102077864 else 102716101
  ((first+(k.val/2)*step:ℕ):ℝ)*(3*trim k-(localHeight k+1):ℕ)-2*trim k

set_option maxRecDepth 12000 in
private theorem growing_gross (k : Fin 15) : growingGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 210 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  let phase : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
  let j := k.val/2
  have fit := k.isLt
  have live : j ≤ grossPhaseSteps phase := by
    dsimp [grossPhaseSteps,j,phase]
    split <;> omega
  have height : 2153+phase.val+2*j=localHeight k := by dsimp [phase,j,localHeight]; omega
  have stepHeight : 2154+phase.val+2*j=localHeight k+1 := by omega
  have rough : panelRough phase j=scale-
      if localHeight k%2=0 then Shared2182.Through252.tables 210 false (Shared2182.Readout.shift (localHeight k))
      else Shared2183.Through252.tables 210 false (Shared2183.Readout.shift (localHeight k)) := by
    rw [←height]
    exact panel_rough_eq phase live
  have actual : panelRough phase j=scale-tables k 210 false 0 := by
    by_cases even : localHeight k%2=0
    · simpa only [tables,ite_eq_left even,Nat.add_zero] using rough
    · simpa only [tables,ite_eq_right even,Nat.add_zero] using rough
  have bound := gross_from_panel_growth phase live
  dsimp only at bound
  rw [actual,initial_rough,stepHeight] at bound
  simpa only [growingGrossLower,panelGrowth,phase,j,trim] using bound

def physicalGrossLower (k : Fin 15) : ℝ :=
  if k.val<2 ∨ 13≤k.val then (trim k:ℝ)*endpointGrossReceipts[k.val]!
  else growingGrossLower k

theorem physical_gross (k : Fin 15) : physicalGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 210 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  unfold physicalGrossLower
  split
  · rename_i edge
    rw [gross_at_endpoint k edge]
  · exact growing_gross k

#print axioms physical_gross

end
end OppermannP2.AdaptiveD9CompactBand2153Through2168
