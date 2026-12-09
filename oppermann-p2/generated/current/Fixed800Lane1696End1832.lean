import Fixed800Lane1696End1824

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1832

def state : State := ⟨⟨sharedWord% "Fixed800State1832-hard-up.bin", sharedWord% "Fixed800State1832-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1832-mark-up.bin", sharedWord% "Fixed800State1832-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1832-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1824 Fixed800Lane1696End1824.state 8 = some state :=
  packedCheck% "extended groups 1824–1832 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 136 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 128 8 Fixed800Anchor1696.state Fixed800Lane1696End1824.state state Fixed800Lane1696End1824.checked batch

end Fixed800Lane1696End1832
