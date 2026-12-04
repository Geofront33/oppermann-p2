import OppermannP2.Analytic.AdaptiveD9ExtendedFastMarker
import OppermannP2.Analytic.AdaptiveD9BandPriceMonotone

/-! The first marker endpoint reuses the spatial words checked with the
shape. Repricing the same rectangle at its anchor gives the same word. -/

namespace OppermannP2.AdaptiveD9CompactMarkerBank.Extended

open Finset BrunBudget
open AdaptiveD9RepricedCells (withPower)
open WeightedFirstMarkedData (Column)
open WeightedMarkedCell (Method)
open VariableD9MarkerBanks (cell)
open private FastValid PowersMatch.eq from OppermannP2.Analytic.AdaptiveD9ExtendedFastMarker

set_option Elab.async false

private theorem withPower_at_anchor {a i r : ℕ} {method : Method}
    (valid : FastValid a i r method) : withPower residuePower32 a i r method=method := by
  cases method with
  | early => rfl
  | direct lin quad =>
    obtain ⟨linear,quadratic⟩ := valid
    simp only [withPower,←linear,←quadratic]
  | completeModulus words =>
    simp only [withPower,←PowersMatch.eq valid]
  | completePrime words =>
    simp only [withPower,←PowersMatch.eq valid]
  | truncateModulus j words =>
    simp only [withPower,←PowersMatch.eq valid.2]
  | truncatePrime j lag words =>
    simp only [withPower,←PowersMatch.eq valid.2.2.1]

theorem FastChecked.spatialSum_eq {Z a i : ℕ} {bank : Bank Z} {col : Column}
    (checked : FastChecked bank a i col) : spatialSum residuePower32 Z a i col=anchorSpatial Z col := by
  obtain ⟨_,_,_,cells⟩ := checked
  unfold spatialSum anchorSpatial
  apply sum_congr rfl
  intro r within
  have data := cells ⟨r,mem_range.mp within⟩
  dsimp only [Fin.val_mk] at data
  rw [withPower_at_anchor data.2.1,data.2.2]

#print axioms FastChecked.spatialSum_eq

end OppermannP2.AdaptiveD9CompactMarkerBank.Extended
