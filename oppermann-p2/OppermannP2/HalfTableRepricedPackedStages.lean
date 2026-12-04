import OppermannP2.HalfTablePackedStages
import OppermannP2.HalfTableRepricedPacked

namespace OppermannP2.HalfTable.Packed

open Lean Elab Command

elab "checkPackedQuarterStage% " window:num ", " start:num ", " count:num ", " stride:num
    ", " input:term : command => liftTermElabM do
  let initial ← Term.elabTermAndSynthesize input (mkConst ``Rows)
  let K := window.getNat
  let lo := start.getNat
  let N := mkRawNatLit
  checkStageBy "quarter" K lo count.getNat stride.getNat initial (runQuarter K)
    (fun index size r => mkApp4 (mkConst ``runQuarter) (N K) (N index) (N size) r)
    (fun done size initial previous next chain step => mkAppN (mkConst ``runQuarter_join)
      #[N K,N lo,N done,N size,initial,previous,next,chain,step])

end OppermannP2.HalfTable.Packed
