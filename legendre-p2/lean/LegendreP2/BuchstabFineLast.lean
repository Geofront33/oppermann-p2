module

public import LegendreP2.BuchstabFineTrace

@[expose] public section

namespace LegendreP2.BuchstabTwoCut.Fine.Ordinary
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 26000
set_option Elab.async false

theorem last_span : Valid 14456 14456 := buchstabFineSpan% finalStep [14456,14456]

end LegendreP2.BuchstabTwoCut.Fine.Ordinary
