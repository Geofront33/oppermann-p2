import Fixed800Lane2808End3056

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End3064

def state : State := ⟨⟨sharedWord% "Fixed800State3064-hard-up.bin", sharedWord% "Fixed800State3064-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3064-mark-up.bin", sharedWord% "Fixed800State3064-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3064-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3056 Fixed800Lane2808End3056.state 8 = some state :=
  packedCheck% "extended groups 3056–3064 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 256 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 248 8 Fixed800Anchor2808.state Fixed800Lane2808End3056.state state Fixed800Lane2808End3056.checked batch

end Fixed800Lane2808End3064
