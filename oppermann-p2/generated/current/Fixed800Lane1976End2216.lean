import Fixed800Lane1976End2208

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1976End2216

def state : State := ⟨⟨sharedWord% "Fixed800State2216-hard-up.bin", sharedWord% "Fixed800State2216-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2216-mark-up.bin", sharedWord% "Fixed800State2216-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2216-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2208 Fixed800Lane1976End2208.state 8 = some state :=
  packedCheck% "extended groups 2208–2216 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 240 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1976 232 8 Fixed800Anchor1976.state Fixed800Lane1976End2208.state state Fixed800Lane1976End2208.checked batch

end Fixed800Lane1976End2216
