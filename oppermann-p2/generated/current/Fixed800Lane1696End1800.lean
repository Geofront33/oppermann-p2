import Fixed800Lane1696End1792

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1800

def state : State := ⟨⟨sharedWord% "Fixed800State1800-hard-up.bin", sharedWord% "Fixed800State1800-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1800-mark-up.bin", sharedWord% "Fixed800State1800-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1800-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1792 Fixed800Lane1696End1792.state 8 = some state :=
  packedCheck% "extended groups 1792–1800 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 104 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 96 8 Fixed800Anchor1696.state Fixed800Lane1696End1792.state state Fixed800Lane1696End1792.checked batch

end Fixed800Lane1696End1800
