import OppermannP2.Stock64TailStages.Batch1928To2056
import OppermannP2.Stock64TailStages.Batch2056To2168
import OppermannP2.Stock64TailStages.Batch2168To2296
import OppermannP2.Stock64TailStages.Batch2296To2336

/-! The archived late tail receipts also provide the endpoint for the stock continuation. -/
namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Stock64TailStages

set_option Elab.async false

theorem lateArchive : TailCertifiedBlock 25000 1928 2336
    Rebate800OrdinaryBoundary1928.packed Rebate800OrdinaryScanReads2334To2336.packed :=
  Batch1928To2056.replay |>.append Batch2056To2168.replay
    |>.append Batch2168To2296.replay |>.append Batch2296To2336.replay

#print axioms lateArchive

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Stock64TailStages
