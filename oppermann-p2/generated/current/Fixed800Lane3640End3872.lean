import Fixed800Lane3640End3864

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3640End3872

def state : State := ⟨⟨sharedWord% "Fixed800State3872-hard-up.bin", sharedWord% "Fixed800State3872-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3872-mark-up.bin", sharedWord% "Fixed800State3872-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3872-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3864 Fixed800Lane3640End3864.state 8 = some state :=
  packedCheck% "extended groups 3864–3872 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3640 Fixed800Anchor3640.state 232 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3640 224 8 Fixed800Anchor3640.state Fixed800Lane3640End3864.state state Fixed800Lane3640End3864.checked batch

end Fixed800Lane3640End3872
