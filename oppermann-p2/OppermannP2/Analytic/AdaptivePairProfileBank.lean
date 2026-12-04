import OppermannP2.Analytic.AdaptivePairProfiles

/-! Typed readouts of the fifteen saved D9 cutoff stations. -/

namespace OppermannP2.AdaptivePairProfileBank

open HalfTable.Packed (Rows)
open AdaptivePairOrders (width mask)
open AdaptivePairProfiles (outputKind)

structure Bank (penalty : Bool) (coeff : AdaptiveProfiles.Coefficients) (seed : Rows) where
  read : ℕ → Rows
  checked : ∀ {p : ℕ}, 47 ≤ p → p ≤ 61 →
    AdaptivePackedAdvance.advance width (mask penalty) coeff outputKind 0 (4*(p+1)) seed =
      some (read p)

open Lean in
private def stationName (ns : Name) (label : String) (bit : ℕ) : Ident :=
  mkIdent (ns ++ Name.mkSimple s!"{label}{4*(bit+1)}")

open Lean in
macro "pairRows% " ns:ident : term => do
  let rows := (List.Ico 47 62).map (stationName ns.getId "row")
  `(#[$rows.toArray,*])

open Lean in
macro "pairBank% " ns:ident : term => do
  let close ← (List.Ico 47 62).toArray.mapM fun bit =>
    `(tactic| next => exact $(stationName ns.getId "through" bit):ident)
  `(⟨fun p => (pairRows% $ns)[p-47]?.getD (0,0),
    by
      intro p lo hi
      interval_cases p
      $[$close:tactic]*⟩)

end OppermannP2.AdaptivePairProfileBank
