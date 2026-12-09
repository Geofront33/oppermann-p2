import Fixed800Lane1696End1944

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1952

def state : State := ⟨⟨sharedWord% "Fixed800State1952-hard-up.bin", sharedWord% "Fixed800State1952-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1952-mark-up.bin", sharedWord% "Fixed800State1952-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1952-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1944 Fixed800Lane1696End1944.state 8 = some state :=
  packedCheck% "extended groups 1944–1952 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 256 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 248 8 Fixed800Anchor1696.state Fixed800Lane1696End1944.state state Fixed800Lane1696End1944.checked batch

end Fixed800Lane1696End1952
