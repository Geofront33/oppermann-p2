import Fixed800Lane1416End1592

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1600

def state : State := ⟨⟨sharedWord% "Fixed800State1600-hard-up.bin", sharedWord% "Fixed800State1600-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1600-mark-up.bin", sharedWord% "Fixed800State1600-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1600-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1592 Fixed800Lane1416End1592.state 8 = some state :=
  packedCheck% "extended groups 1592–1600 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 184 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 176 8 Fixed800Anchor1416.state Fixed800Lane1416End1592.state state Fixed800Lane1416End1592.checked batch

end Fixed800Lane1416End1600
