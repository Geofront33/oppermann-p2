import Fixed800Lane1976End2120

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1976End2128

def state : State := ⟨⟨sharedWord% "Fixed800State2128-hard-up.bin", sharedWord% "Fixed800State2128-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2128-mark-up.bin", sharedWord% "Fixed800State2128-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2128-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2120 Fixed800Lane1976End2120.state 8 = some state :=
  packedCheck% "extended groups 2120–2128 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 152 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1976 144 8 Fixed800Anchor1976.state Fixed800Lane1976End2120.state state Fixed800Lane1976End2120.checked batch

end Fixed800Lane1976End2128
