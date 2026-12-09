import Fixed800Lane1136End1256

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1136End1264

def state : State := ⟨⟨sharedWord% "Fixed800State1264-hard-up.bin", sharedWord% "Fixed800State1264-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1264-mark-up.bin", sharedWord% "Fixed800State1264-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1264-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1256 Fixed800Lane1136End1256.state 8 = some state :=
  packedCheck% "extended groups 1256–1264 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1136 Fixed800Anchor1136.state 128 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1136 120 8 Fixed800Anchor1136.state Fixed800Lane1136End1256.state state Fixed800Lane1136End1256.checked batch

end Fixed800Lane1136End1264
