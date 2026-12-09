import Fixed800Lane1416End1624

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1632

def state : State := ⟨⟨sharedWord% "Fixed800State1632-hard-up.bin", sharedWord% "Fixed800State1632-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1632-mark-up.bin", sharedWord% "Fixed800State1632-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1632-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1624 Fixed800Lane1416End1624.state 8 = some state :=
  packedCheck% "extended groups 1624–1632 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 216 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 208 8 Fixed800Anchor1416.state Fixed800Lane1416End1624.state state Fixed800Lane1416End1624.checked batch

end Fixed800Lane1416End1632
