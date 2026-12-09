import Fixed800Lane1136End1352

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1136End1360

def state : State := ⟨⟨sharedWord% "Fixed800State1360-hard-up.bin", sharedWord% "Fixed800State1360-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1360-mark-up.bin", sharedWord% "Fixed800State1360-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1360-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1352 Fixed800Lane1136End1352.state 8 = some state :=
  packedCheck% "extended groups 1352–1360 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1136 Fixed800Anchor1136.state 224 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1136 216 8 Fixed800Anchor1136.state Fixed800Lane1136End1352.state state Fixed800Lane1136End1352.checked batch

end Fixed800Lane1136End1360
