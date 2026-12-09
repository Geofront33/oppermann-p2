import Fixed800Lane1976End2104

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1976End2112

def state : State := ⟨⟨sharedWord% "Fixed800State2112-hard-up.bin", sharedWord% "Fixed800State2112-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2112-mark-up.bin", sharedWord% "Fixed800State2112-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2112-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2104 Fixed800Lane1976End2104.state 8 = some state :=
  packedCheck% "extended groups 2104–2112 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 136 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1976 128 8 Fixed800Anchor1976.state Fixed800Lane1976End2104.state state Fixed800Lane1976End2104.checked batch

end Fixed800Lane1976End2112
