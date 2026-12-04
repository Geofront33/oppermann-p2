import OppermannP2.Analytic.D9WeightedRefund590Region
import OppermannP2.Analytic.D9UnitPairsComplement

/-! H590's low analytic boxes and the remaining physical rows share no pair. -/

namespace OppermannP2.D9Terminal.H590Analytic

open Finset LegendreP2 SievePointwise
open HalfTable (halfTableVolume scale)
open DyadicPrimeMass (boundary)

set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

attribute [local irreducible] lowPairs UnitComplement.pairSet

theorem mixed_refund {n A a J Y δ rows cols G : ℕ}
    (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (lo : 2^2360≤((n+1)^2-1)^4) (physical : 2^a≤((n+1)^2-1)^4)
    (past : a≤2604) (fit : 256+rows≤384) (yp : 0<Y) (jy : Y≤J)
    (gap : J+1153=2361+Y+δ)
    (quote : G≤∑ i∈range rows,UnitComplement.rowCredit 256 70 a J Y cols i) :
    ((77062170577*1153*(696+δ)/(Y*696)+G:ℕ):ℝ)*Y*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J Y m := by
  let upper := UnitComplement.pairSet 256 70 a J Y rows cols
  have disj : Disjoint lowPairs upper := by
    apply disjoint_left.mpr
    intro r low high
    obtain ⟨before,offDiag⟩ := lowPairBox low
    rcases UnitComplement.pairSet_bits (by decide : 160≤256) high with rightSide|diagonal
    · exact (not_le_of_gt before) rightSide
    · exact (ne_of_lt offDiag) diagonal
  exact refund_of_regions one lowPairs upper disj (fun _ => lowPairGood)
    (fun _ => UnitComplement.pairSet_good (by decide)) (low_growth large side lo gap)
    (UnitComplement.pairMass_from_read large physical (by decide) past fit yp jy quote)

#print axioms mixed_refund

end OppermannP2.D9Terminal.H590Analytic
