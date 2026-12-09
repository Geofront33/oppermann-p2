import Fixed800Lane1976End2136

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1976End2144

def state : State := ⟨⟨sharedWord% "Fixed800State2144-hard-up.bin", sharedWord% "Fixed800State2144-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2144-mark-up.bin", sharedWord% "Fixed800State2144-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2144-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2136 Fixed800Lane1976End2136.state 8 = some state :=
  packedCheck% "extended groups 2136–2144 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 168 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1976 160 8 Fixed800Anchor1976.state Fixed800Lane1976End2136.state state Fixed800Lane1976End2136.checked batch

end Fixed800Lane1976End2144
