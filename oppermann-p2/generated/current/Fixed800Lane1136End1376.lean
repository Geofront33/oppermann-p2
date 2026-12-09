import Fixed800Lane1136End1368

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1136End1376

def state : State := ⟨⟨sharedWord% "Fixed800State1376-hard-up.bin", sharedWord% "Fixed800State1376-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1376-mark-up.bin", sharedWord% "Fixed800State1376-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1376-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1368 Fixed800Lane1136End1368.state 8 = some state :=
  packedCheck% "extended groups 1368–1376 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1136 Fixed800Anchor1136.state 240 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1136 232 8 Fixed800Anchor1136.state Fixed800Lane1136End1368.state state Fixed800Lane1136End1368.checked batch

end Fixed800Lane1136End1376
