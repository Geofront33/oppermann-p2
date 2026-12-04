module

public import LegendreP2.DyadicQuarterState2097
public import LegendreP2.DyadicQuarterRefundReplay

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter.Row2097
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

noncomputable def anchor : Ledger := (output,0,0)

namespace Fees
checkQuarterRefund% 212,312,5 from anchor
end Fees

theorem fees : audit 212 anchor 100=some Fees.output := Fees.checked

theorem base_read : 8782868544217+projected output false 0=S := by decide +kernel

theorem tail_read : tailMarks output=229728298136 := by decide +kernel

theorem refund_read : Fees.output.2.1+Fees.output.2.2=172289161176 := by decide +kernel

end LegendreP2.DyadicBlockMachine.Fine.Quarter.Row2097
