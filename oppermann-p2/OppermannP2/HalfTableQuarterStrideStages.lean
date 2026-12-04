import OppermannP2.HalfTableQuarterStride
import OppermannP2.HalfTablePackedStages

namespace OppermannP2.HalfTable.Packed

open Lean Meta Elab Command
open private readStageRow from OppermannP2.HalfTablePackedStages
open private declareRow declareCheck from OppermannP2.HalfTablePackedTrace

/-- Materialize the aligned checkpoint and prove its projection by kernel reduction. -/
elab "checkQuarterSeed% " count:num ", " input:term : command => liftTermElabM do
  let named ← Term.elabTermAndSynthesize input (mkConst ``Rows)
  let value ← readStageRow named
  let ns ← getCurrNamespace
  let selected ← declareRow (Name.str ns "output") (selectRows count.getNat value)
  let projection := mkApp2 (mkConst ``selectRows) (mkRawNatLit count.getNat) named
  let _ ← declareCheck (Name.str ns "selected") projection selected (← mkEqRefl selected)

elab "checkPackedQuarterStrideStage% " window:num ", " start:num ", " count:num ", " stride:num
    ", " input:term : command => liftTermElabM do
  let initial ← Term.elabTermAndSynthesize input (mkConst ``Rows)
  let K := window.getNat
  let lo := start.getNat
  let N := mkRawNatLit
  checkStageBy "quarter stride" K lo count.getNat stride.getNat initial (runQuarter4 K)
    (fun index size r => mkApp4 (mkConst ``runQuarter4) (N K) (N index) (N size) r)
    (fun done size inputRow prior finalRow firstChecked lastChecked =>
      mkAppN (mkConst ``runQuarter4_join)
        #[N K,N lo,N done,N size,inputRow,prior,finalRow,firstChecked,lastChecked])

end OppermannP2.HalfTable.Packed
