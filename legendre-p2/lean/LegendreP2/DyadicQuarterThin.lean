module

public import LegendreP2.DyadicQuarterValue2099
public import LegendreP2.DyadicQuarterActual

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
attribute [local irreducible] initial run audit projected tailMarks

theorem row2099 : Verified 2099 8783034372305 173898668860 227289983857 :=
  ⟨Row2099.input,Row2099.output,Row2099.Fees.output,Row2099.seed_eq,
    Row2099.transition,Row2099.fees,Row2099.base_read,Row2099.tail_read,Row2099.refund_read⟩

end LegendreP2.DyadicBlockMachine.Fine.Quarter
