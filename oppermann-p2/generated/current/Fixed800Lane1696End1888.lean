import Fixed800Lane1696End1880

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1888

def state : State := ⟨⟨sharedWord% "Fixed800State1888-hard-up.bin", sharedWord% "Fixed800State1888-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1888-mark-up.bin", sharedWord% "Fixed800State1888-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1888-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1880 Fixed800Lane1696End1880.state 8 = some state :=
  packedCheck% "extended groups 1880–1888 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 192 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 184 8 Fixed800Anchor1696.state Fixed800Lane1696End1880.state state Fixed800Lane1696End1880.checked batch

end Fixed800Lane1696End1888
