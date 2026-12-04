import OppermannP2.Analytic.AdaptiveD9CompactBand2021Through2037.GrossSteps
import OppermannP2.Analytic.AdaptiveD9CompactBand2021Through2037.Gross

/-! The two checked slopes cover the initial sieve income throughout the
band. The last two heights use their exact gross receipts. -/

namespace OppermannP2.AdaptiveD9CompactBand2021Through2037

open HalfTable (scale)

noncomputable section

open HalfTable.Packed.AdaptiveD9CompactD3

attribute [local irreducible] Shared2036.Through252.tables Shared2037.Through252.tables
  panelRough FineD9.initialWord grossReceipts tables

def growingGrossLower (k : Fin 16) : ℝ :=
  let first := if k.val%2=0 then 8787828085101 else 8787885303260
  let step := if k.val%2=0 then 105342803 else 104643875
  ((first+(k.val/2)*step:ℕ):ℝ)*(3*trim k-(localHeight k+1):ℕ)-2*trim k

set_option maxRecDepth 12000 in
private theorem growing_gross (k : Fin 16) : growingGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 197 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  let phase : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by decide)⟩
  let j := k.val/2
  have fit := k.isLt
  have live : j ≤ 7 := by unfold j; omega
  have height : 2021+phase.val+2*j=localHeight k := by dsimp [phase,j,localHeight]; omega
  have stepHeight : 2022+phase.val+2*j=localHeight k+1 := by omega
  have rough : panelRough phase j=scale-
      if localHeight k%2=0 then Shared2036.Through252.tables 197 false (Shared2036.Readout.shift (localHeight k))
      else Shared2037.Through252.tables 197 false (Shared2037.Readout.shift (localHeight k)) := by
    rw [←height]
    exact panel_rough_eq phase live
  have actual : panelRough phase j=scale-tables k 197 false 0 := by
    by_cases even : localHeight k%2=0
    · simpa only [tables,ite_eq_left even,Nat.add_zero] using rough
    · simpa only [tables,ite_eq_right even,Nat.add_zero] using rough
  have bound := gross_from_panel_growth phase live
  dsimp only at bound
  rw [actual,initial_rough,stepHeight] at bound
  simpa only [growingGrossLower,panelGrowth,phase,j,trim] using bound

def physicalGrossLower (k : Fin 16) : ℝ :=
  if 14 ≤ k.val then (trim k:ℝ)*grossReceipts[k.val]!
  else growingGrossLower k

theorem physical_gross (k : Fin 16) : physicalGrossLower k ≤
    (trim k:ℝ)*((scale-tables k 197 false 0)*FineD9.initialWord (localHeight k+1) (trim k)/scale:ℕ) := by
  unfold physicalGrossLower
  split
  · rw [gross_eq k]
  · exact growing_gross k

#print axioms physical_gross

end
end OppermannP2.AdaptiveD9CompactBand2021Through2037
