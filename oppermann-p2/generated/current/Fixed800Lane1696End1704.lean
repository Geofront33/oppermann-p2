import Fixed800Anchor1696

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1704

def state : State := ⟨⟨sharedWord% "Fixed800State1704-hard-up.bin", sharedWord% "Fixed800State1704-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1704-mark-up.bin", sharedWord% "Fixed800State1704-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1704-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 8 = some state :=
  packedCheck% "extended groups 1696–1704 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 8 = some state :=
  batch

end Fixed800Lane1696End1704
