import Fixed800Lane1696End1768

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1776

def state : State := ⟨⟨sharedWord% "Fixed800State1776-hard-up.bin", sharedWord% "Fixed800State1776-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1776-mark-up.bin", sharedWord% "Fixed800State1776-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1776-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1768 Fixed800Lane1696End1768.state 8 = some state :=
  packedCheck% "extended groups 1768–1776 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 80 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 72 8 Fixed800Anchor1696.state Fixed800Lane1696End1768.state state Fixed800Lane1696End1768.checked batch

end Fixed800Lane1696End1776
