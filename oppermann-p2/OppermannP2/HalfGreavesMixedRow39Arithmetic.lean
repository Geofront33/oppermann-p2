import OppermannP2.HalfGreavesMixedRow39Data
import OppermannP2.HalfGreavesMixedMargin

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


noncomputable def rowCost := MixedPhysical.cost row .eight bounds

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
