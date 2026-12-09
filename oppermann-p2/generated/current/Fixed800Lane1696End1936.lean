import Fixed800Lane1696End1928

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1936

def state : State := ⟨⟨sharedWord% "Fixed800State1936-hard-up.bin", sharedWord% "Fixed800State1936-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1936-mark-up.bin", sharedWord% "Fixed800State1936-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1936-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1928 Fixed800Lane1696End1928.state 8 = some state :=
  packedCheck% "extended groups 1928–1936 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 240 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 232 8 Fixed800Anchor1696.state Fixed800Lane1696End1928.state state Fixed800Lane1696End1928.checked batch

end Fixed800Lane1696End1936
