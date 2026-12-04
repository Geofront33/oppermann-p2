import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanReads6To10
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch10To22
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch22To38
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanBatch38To70

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch6To70
open Rebate800StageReads (routing_checked)
set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem replay6 : WideCertifiedBlock 25000 6 10
    Rebate800OrdinaryScan2To6.packed Rebate800OrdinaryScanReads6To10.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads6To10.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay10 : WideCertifiedBlock 25000 10 14
    Rebate800OrdinaryScanReads6To10.packed Rebate800OrdinaryScanReads10To14.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads10To14.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay14 : WideCertifiedBlock 25000 14 18
    Rebate800OrdinaryScanReads10To14.packed Rebate800OrdinaryScanReads14To18.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads14To18.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay18 : WideCertifiedBlock 25000 18 22
    Rebate800OrdinaryScanReads14To18.packed Rebate800OrdinaryScanReads18To22.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads18To22.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay22 : WideCertifiedBlock 25000 22 26
    Rebate800OrdinaryScanBatch10To22.packed Rebate800OrdinaryScanReads22To26.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads22To26.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay26 : WideCertifiedBlock 25000 26 30
    Rebate800OrdinaryScanReads22To26.packed Rebate800OrdinaryScanReads26To30.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads26To30.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay30 : WideCertifiedBlock 25000 30 34
    Rebate800OrdinaryScanReads26To30.packed Rebate800OrdinaryScanReads30To34.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads30To34.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay34 : WideCertifiedBlock 25000 34 38
    Rebate800OrdinaryScanReads30To34.packed Rebate800OrdinaryScanReads34To38.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads34To38.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay38 : WideCertifiedBlock 25000 38 42
    Rebate800OrdinaryScanBatch22To38.packed Rebate800OrdinaryScanReads38To42.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads38To42.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay42 : WideCertifiedBlock 25000 42 46
    Rebate800OrdinaryScanReads38To42.packed Rebate800OrdinaryScanReads42To46.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads42To46.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay46 : WideCertifiedBlock 25000 46 50
    Rebate800OrdinaryScanReads42To46.packed Rebate800OrdinaryScanReads46To50.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads46To50.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay50 : WideCertifiedBlock 25000 50 54
    Rebate800OrdinaryScanReads46To50.packed Rebate800OrdinaryScanReads50To54.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads50To54.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay54 : WideCertifiedBlock 25000 54 58
    Rebate800OrdinaryScanReads50To54.packed Rebate800OrdinaryScanReads54To58.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads54To58.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay58 : WideCertifiedBlock 25000 58 62
    Rebate800OrdinaryScanReads54To58.packed Rebate800OrdinaryScanReads58To62.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads58To62.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay62 : WideCertifiedBlock 25000 62 66
    Rebate800OrdinaryScanReads58To62.packed Rebate800OrdinaryScanReads62To66.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads62To66.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

private theorem replay66 : WideCertifiedBlock 25000 66 70
    Rebate800OrdinaryScanReads62To66.packed Rebate800OrdinaryScanReads66To70.packed := by
  apply reuse_scan Rebate800OrdinaryScanReads66To70.checked
  · exact headSliceFor_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact routing_checked

theorem replay : WideCertifiedBlock 25000 6 70
    Rebate800OrdinaryScan2To6.packed Rebate800OrdinaryScanReads66To70.packed :=
  replay6 |>.append replay10 |>.append replay14 |>.append replay18 |>.append replay22 |>.append replay26 |>.append replay30 |>.append replay34 |>.append replay38 |>.append replay42 |>.append replay46 |>.append replay50 |>.append replay54 |>.append replay58 |>.append replay62 |>.append replay66

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows.Batch6To70
