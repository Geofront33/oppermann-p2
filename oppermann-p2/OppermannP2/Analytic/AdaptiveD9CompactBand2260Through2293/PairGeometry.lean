import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry0
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry32
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry64
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry96
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry128
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry160
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry192
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry224
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry256
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry288
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry320
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry352
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry384
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2293.PairGeometry416

/-! The same fixed pair geometry is valid on both parities and is checked
only at the initial height. -/

namespace OppermannP2.AdaptiveD9CompactBand2260Through2293

open AdaptivePairSpatialWord
open AdaptivePairRepriced (Choice profile)
open BrunBudget

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem route_geometry (i : Fin 441) : PairRouteGeometry i.val (routeChoice i) := by
  by_cases next0 : i.val < 32
  · exact routeGeometry_of_block pairGeometry0 (by omega) (by omega)
  by_cases next32 : i.val < 64
  · exact routeGeometry_of_block pairGeometry32 (by omega) (by omega)
  by_cases next64 : i.val < 96
  · exact routeGeometry_of_block pairGeometry64 (by omega) (by omega)
  by_cases next96 : i.val < 128
  · exact routeGeometry_of_block pairGeometry96 (by omega) (by omega)
  by_cases next128 : i.val < 160
  · exact routeGeometry_of_block pairGeometry128 (by omega) (by omega)
  by_cases next160 : i.val < 192
  · exact routeGeometry_of_block pairGeometry160 (by omega) (by omega)
  by_cases next192 : i.val < 224
  · exact routeGeometry_of_block pairGeometry192 (by omega) (by omega)
  by_cases next224 : i.val < 256
  · exact routeGeometry_of_block pairGeometry224 (by omega) (by omega)
  by_cases next256 : i.val < 288
  · exact routeGeometry_of_block pairGeometry256 (by omega) (by omega)
  by_cases next288 : i.val < 320
  · exact routeGeometry_of_block pairGeometry288 (by omega) (by omega)
  by_cases next320 : i.val < 352
  · exact routeGeometry_of_block pairGeometry320 (by omega) (by omega)
  by_cases next352 : i.val < 384
  · exact routeGeometry_of_block pairGeometry352 (by omega) (by omega)
  by_cases next384 : i.val < 416
  · exact routeGeometry_of_block pairGeometry384 (by omega) (by omega)
  exact routeGeometry_of_block pairGeometry416 (by omega) (by omega)

theorem route_geometry_gaps (i : Fin 441) : 127≤(routeChoice i).p+(routeChoice i).q ∧
    (routeChoice i).p+(routeChoice i).q≤181 :=
  ⟨(route_geometry i).2.2.1,(route_geometry i).2.2.2.1⟩

theorem route_expression_fit (i : Fin 441) {a : ℕ} (lo : 2260≤a) :
    (pairExpressionFor i.val (routeChoice i)).Fits a :=
  ((route_geometry i).2.2.2.2.1).mono lo

theorem route_expression_slack (i : Fin 441) : (pairExpressionFor i.val (routeChoice i)).slack≤15226 := by
  have geometry := route_geometry i
  have norm : ((fractionWord (62*233) 100):ℝ)/unit ≤ 145 := by norm_num [fractionWord,ceilDiv,unit]
  have bound : (pairExpressionFor i.val (routeChoice i)).slack ≤ (105:ℝ)*145+1 := by
    apply spatialExpression_slack_of_norm norm geometry.1 geometry.2.1
    intro k hk
    have range := List.Ico.mem.mp hk
    have iEq : (⟨k-1,by omega⟩ : Fin 15).val+1=k := by dsimp; omega
    rw [←iEq]
    exact geometry.2.2.2.2.2 ⟨k-1,by omega⟩
  exact bound.trans (by norm_num)

#print axioms route_geometry_gaps
#print axioms route_expression_fit
#print axioms route_expression_slack

end OppermannP2.AdaptiveD9CompactBand2260Through2293
