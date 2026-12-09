import Fixed800Lane2808End3032

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End3040

def state : State := ⟨⟨sharedWord% "Fixed800State3040-hard-up.bin", sharedWord% "Fixed800State3040-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3040-mark-up.bin", sharedWord% "Fixed800State3040-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3040-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3032 Fixed800Lane2808End3032.state 8 = some state :=
  packedCheck% "extended groups 3032–3040 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 232 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 224 8 Fixed800Anchor2808.state Fixed800Lane2808End3032.state state Fixed800Lane2808End3032.checked batch

end Fixed800Lane2808End3040
