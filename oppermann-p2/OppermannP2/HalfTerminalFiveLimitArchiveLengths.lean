import OppermannP2.HalfTerminalFiveLimitArchive
import OppermannP2.HalfTerminalFiveLimitLengthCache

/-! Materialized subtree lengths for all archived observation stages. -/

namespace OppermannP2.HalfTerminalFive.LimitArchive

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 0

def lengths : CeilingBankLengths := fiveCeilingLengthCache% bank

theorem lengths_checked : bank.lengthTree=lengths := fiveCeilingLengthProof% bank, lengths, 8

#print axioms lengths_checked

end OppermannP2.HalfTerminalFive.LimitArchive
