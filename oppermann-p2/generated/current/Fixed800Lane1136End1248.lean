import Fixed800Lane1136End1240

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1136End1248

def state : State := ⟨⟨sharedWord% "Fixed800State1248-hard-up.bin", sharedWord% "Fixed800State1248-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1248-mark-up.bin", sharedWord% "Fixed800State1248-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1248-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1240 Fixed800Lane1136End1240.state 8 = some state :=
  packedCheck% "extended groups 1240–1248 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1136 Fixed800Anchor1136.state 112 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1136 104 8 Fixed800Anchor1136.state Fixed800Lane1136End1240.state state Fixed800Lane1136End1240.checked batch

end Fixed800Lane1136End1248
