import Fixed800Lane2248End2264

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2248End2272

def state : State := ⟨⟨sharedWord% "Fixed800State2272-hard-up.bin", sharedWord% "Fixed800State2272-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2272-mark-up.bin", sharedWord% "Fixed800State2272-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2272-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2264 Fixed800Lane2248End2264.state 8 = some state :=
  packedCheck% "extended groups 2264–2272 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2248 Fixed800Anchor2248.state 24 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2248 16 8 Fixed800Anchor2248.state Fixed800Lane2248End2264.state state Fixed800Lane2248End2264.checked batch

end Fixed800Lane2248End2272
