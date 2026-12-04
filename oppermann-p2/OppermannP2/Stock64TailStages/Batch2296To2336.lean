import OppermannP2.HalfTerminalQuadraticStock64TailStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch2296To2328
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch2328To2336

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Stock64TailStages.Batch2296To2336
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000

theorem replay : TailCertifiedBlock 25000 2296 2336
    Rebate800OrdinaryBoundary2296.packed Rebate800OrdinaryScanReads2334To2336.packed :=
  (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2296To2298.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2298To2300.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2300To2302.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2302To2304.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2304To2306.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2306To2308.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2308To2310.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2310To2312.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2312To2314.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2314To2316.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2316To2318.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2318To2320.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2320To2322.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2322To2324.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2324To2326.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2326To2328.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2328To2330.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2330To2332.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2332To2334.checked routing_checked)
    |>.append (reuse_tail_full_quadratic_scan Rebate800OrdinaryScanReads2334To2336.checked routing_checked)

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Stock64TailStages.Batch2296To2336
