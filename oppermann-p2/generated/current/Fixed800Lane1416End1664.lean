import Fixed800Lane1416End1656

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1664

def state : State := ⟨⟨sharedWord% "Fixed800State1664-hard-up.bin", sharedWord% "Fixed800State1664-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1664-mark-up.bin", sharedWord% "Fixed800State1664-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1664-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1656 Fixed800Lane1416End1656.state 8 = some state :=
  packedCheck% "extended groups 1656–1664 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 248 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 240 8 Fixed800Anchor1416.state Fixed800Lane1416End1656.state state Fixed800Lane1416End1656.checked batch

end Fixed800Lane1416End1664
