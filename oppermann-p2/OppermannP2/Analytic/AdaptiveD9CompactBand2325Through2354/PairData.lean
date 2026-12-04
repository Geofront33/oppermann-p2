import OppermannP2.Analytic.AdaptiveD9VariableData

namespace OppermannP2.AdaptiveD9CompactBand2325Through2354

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000


-- Pair data SHA-256 b1a19a57174e7df18ab0997a2f4a3f83321b4bfca7d57642367d326a89591d8d
def choiceData : Array AdaptivePairRepriced.Choice :=
  d9VariablePairData% "data/compact-d9/compression/2293-2354-z239/proof-inputs/2325-2354/common/pairs.tsv"

end OppermannP2.AdaptiveD9CompactBand2325Through2354
