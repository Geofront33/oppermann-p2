import Fixed800Lane2808End3000

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End3008

def state : State := ⟨⟨sharedWord% "Fixed800State3008-hard-up.bin", sharedWord% "Fixed800State3008-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3008-mark-up.bin", sharedWord% "Fixed800State3008-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3008-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3000 Fixed800Lane2808End3000.state 8 = some state :=
  packedCheck% "extended groups 3000–3008 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 200 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 192 8 Fixed800Anchor2808.state Fixed800Lane2808End3000.state state Fixed800Lane2808End3000.checked batch

end Fixed800Lane2808End3008
