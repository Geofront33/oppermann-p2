import OppermannP2.Analytic.AdaptiveD9CompactBand2075Through2096.GrossSteps
import OppermannP2.Analytic.AdaptiveD9CompactBand2075Through2096.Gross

/-! The two checked slopes cover the initial sieve income throughout the
band. The last two heights use their exact gross receipts. -/

namespace OppermannP2.AdaptiveD9CompactBand2075Through2096

open HalfTable (scale)

noncomputable section

open HalfTable.Packed.AdaptiveD9CompactD3

attribute [local irreducible] Shared2096.Through252.tables Shared2095.Through252.tables
  panelRough FineD9.initialWord grossReceipts tables

def growingGrossLower (k : Fin 21) : ℝ :=
  let first := if k.val%2=0 then 8787916310999 else 8787971553067
  let step := if k.val%2=0 then 98018539 else 98658726
  ((first+(k.val/2)*step:ℕ):ℝ)*(3*trim k-(localHeight k+1):ℕ)-2*trim k

set_option maxRecDepth 12000 in
private theorem growing_gross (k : Fin 21) : growingGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 202 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  let phase : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
  let j := k.val/2
  have fit := k.isLt
  have live : j ≤ grossPhaseSteps phase := by dsimp [grossPhaseSteps,j,phase]; omega
  have height : 2075+phase.val+2*j=localHeight k := by dsimp [phase,j,localHeight]; omega
  have stepHeight : 2076+phase.val+2*j=localHeight k+1 := by omega
  have rough : panelRough phase j=scale-
      if localHeight k%2=0 then Shared2096.Through252.tables 202 false (Shared2096.Readout.shift (localHeight k))
      else Shared2095.Through252.tables 202 false (Shared2095.Readout.shift (localHeight k)) := by
    rw [←height]
    exact panel_rough_eq phase live
  have actual : panelRough phase j=scale-tables k 202 false 0 := by
    by_cases even : localHeight k%2=0
    · simpa only [tables,ite_eq_left even,Nat.add_zero] using rough
    · simpa only [tables,ite_eq_right even,Nat.add_zero] using rough
  have bound := gross_from_panel_growth phase live
  dsimp only at bound
  rw [actual,initial_rough,stepHeight] at bound
  simpa only [growingGrossLower,panelGrowth,phase,j,trim] using bound

def physicalGrossLower (k : Fin 21) : ℝ :=
  if 19 ≤ k.val then (trim k:ℝ)*grossReceipts[k.val]!
  else growingGrossLower k

theorem physical_gross (k : Fin 21) : physicalGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 202 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  unfold physicalGrossLower
  split
  · rw [gross_eq k]
  · exact growing_gross k

#print axioms physical_gross

end
end OppermannP2.AdaptiveD9CompactBand2075Through2096
