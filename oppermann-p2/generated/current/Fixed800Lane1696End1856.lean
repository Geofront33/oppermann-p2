import Fixed800Lane1696End1848

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1856

def state : State := ⟨⟨sharedWord% "Fixed800State1856-hard-up.bin", sharedWord% "Fixed800State1856-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1856-mark-up.bin", sharedWord% "Fixed800State1856-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1856-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1848 Fixed800Lane1696End1848.state 8 = some state :=
  packedCheck% "extended groups 1848–1856 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 160 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 152 8 Fixed800Anchor1696.state Fixed800Lane1696End1848.state state Fixed800Lane1696End1848.checked batch

end Fixed800Lane1696End1856
