import Fixed800Lane1976End2232

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1976End2240

def state : State := ⟨⟨sharedWord% "Fixed800State2240-hard-up.bin", sharedWord% "Fixed800State2240-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2240-mark-up.bin", sharedWord% "Fixed800State2240-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2240-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2232 Fixed800Lane1976End2232.state 8 = some state :=
  packedCheck% "extended groups 2232–2240 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 264 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1976 256 8 Fixed800Anchor1976.state Fixed800Lane1976End2232.state state Fixed800Lane1976End2232.checked batch

end Fixed800Lane1976End2240
