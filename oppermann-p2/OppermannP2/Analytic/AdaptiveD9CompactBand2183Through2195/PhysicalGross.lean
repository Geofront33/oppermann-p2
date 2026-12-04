import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.GrossSteps
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.Prices

/-! The checked slopes bound the initial sieve income between the endpoints.
The first and last height on each parity use their exact gross receipts. -/

namespace OppermannP2.AdaptiveD9CompactBand2183Through2195

open HalfTable (scale)

noncomputable section

open HalfTable.Packed.AdaptiveD9CompactD3

def endpointGrossReceipts : Array ℕ := #[8392574063377,8384398365222,8393047981158,8384879244267,8393519947848,8385358166444,8393989979644,8385835147911,8394458092595,8386310204628,8394924302553,8386783352439]

private theorem gross_at_endpoint (k : Fin 12) (edge : k.val<2 ∨ 10≤k.val) :
    (scale-tables k 213 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale=endpointGrossReceipts[k.val]! := by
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
  · decide +kernel
  · decide +kernel

attribute [local irreducible] Shared2196.Through252.tables Shared2195.Through252.tables
  panelRough FineD9.initialWord endpointGrossReceipts tables

def growingGrossLower (k : Fin 12) : ℝ :=
  let first := if k.val%2=0 then 8787518725184 else 8787573556485
  let step := if k.val%2=0 then 104149328 else 103512967
  ((first+(k.val/2)*step:ℕ):ℝ)*(3*trim k-(localHeight k+1):ℕ)-2*trim k

set_option maxRecDepth 12000 in
private theorem growing_gross (k : Fin 12) : growingGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 213 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  let phase : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
  let j := k.val/2
  have fit := k.isLt
  have live : j ≤ grossPhaseSteps phase := by
    dsimp [grossPhaseSteps,j,phase]
    split <;> omega
  have height : 2183+phase.val+2*j=localHeight k := by dsimp [phase,j,localHeight]; omega
  have stepHeight : 2184+phase.val+2*j=localHeight k+1 := by omega
  have rough : panelRough phase j=scale-
      if localHeight k%2=0 then Shared2196.Through252.tables 213 false (Shared2196.Readout.shift (localHeight k))
      else Shared2195.Through252.tables 213 false (Shared2195.Readout.shift (localHeight k)) := by
    rw [←height]
    exact panel_rough_eq phase live
  have actual : panelRough phase j=scale-tables k 213 false 0 := by
    by_cases even : localHeight k%2=0
    · simpa only [tables,ite_eq_left even,Nat.add_zero] using rough
    · simpa only [tables,ite_eq_right even,Nat.add_zero] using rough
  have bound := gross_from_panel_growth phase live
  dsimp only at bound
  rw [actual,initial_rough,stepHeight] at bound
  simpa only [growingGrossLower,panelGrowth,phase,j,trim] using bound

def physicalGrossLower (k : Fin 12) : ℝ :=
  if k.val<2 ∨ 10≤k.val then (trim k:ℝ)*endpointGrossReceipts[k.val]!
  else growingGrossLower k

theorem physical_gross (k : Fin 12) : physicalGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 213 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  unfold physicalGrossLower
  split
  · rename_i edge
    rw [gross_at_endpoint k edge]
  · exact growing_gross k

#print axioms physical_gross

end
end OppermannP2.AdaptiveD9CompactBand2183Through2195
