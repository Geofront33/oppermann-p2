module

public import LegendreP2.BuchstabFineTrace

@[expose] public section

namespace LegendreP2.BuchstabTwoCut.Fine.Ordinary
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 26000
set_option Elab.async false

theorem first_span : Valid 10968 11064 := buchstabFineSpan% firstStep [10968,11064]
theorem extra_span : Valid 14464 14464 := buchstabFineSpan% extraStep [14464,14464]

end LegendreP2.BuchstabTwoCut.Fine.Ordinary
