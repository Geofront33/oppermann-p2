import Fixed800ReplayJoin
import SharedWordReader
import WordCertificate

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Anchor2808

def state : State := ⟨⟨sharedWord% "Fixed800State2808-hard-up.bin", sharedWord% "Fixed800State2808-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2808-mark-up.bin", sharedWord% "Fixed800State2808-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2808-carry.bin"⟩

end Fixed800Anchor2808
