import Fixed800Lane2808End2904

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End2912

def state : State := ⟨⟨sharedWord% "Fixed800State2912-hard-up.bin", sharedWord% "Fixed800State2912-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2912-mark-up.bin", sharedWord% "Fixed800State2912-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2912-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2904 Fixed800Lane2808End2904.state 8 = some state :=
  packedCheck% "extended groups 2904–2912 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 104 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 96 8 Fixed800Anchor2808.state Fixed800Lane2808End2904.state state Fixed800Lane2808End2904.checked batch

end Fixed800Lane2808End2912
